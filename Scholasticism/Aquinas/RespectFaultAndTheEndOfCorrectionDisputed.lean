import Scholasticism.Aquinas.CorrectionOfficeAndOccasionDisputed

namespace Aquinas.RespectFaultAndTheEndOfCorrectionDisputed

/-- II-II.33.4, arg. 1. The objector reads Exodus 19 and the account of Uzzah typologically, extending the prohibited touch to all correction of a superior by a subordinate. -/
theorem the_mountain_and_ark_objection_requires_identifying_all_admonition_of_a_superior_with_the_forbidden_touch
    {A : Type}
    (admonishesSuperior fallsUnderType forbidden : A → Prop)
    (act : A)
    (correction : admonishesSuperior act)
    (typology : ∀ a, admonishesSuperior a → fallsUnderType a)
    (prohibition : ∀ a, fallsUnderType a → forbidden a) :
    forbidden act := prohibition act (typology act correction)

/-- II-II.33.4, arg. 2. The objection interprets the public resistance in Galatians 2 and the Gloss’s “as an equal” without distinguishing public and private forms. -/
theorem the_glosss_description_of_paul_as_a_peer_would_exclude_a_subordinate_only_if_parity_were_required_for_every_kind_of_admonition
    {P : Type}
    (equalOffice mayAdmonish : P → P → Prop)
    (subordinate prelate : P)
    (difference : ¬ equalOffice subordinate prelate)
    (parity : ∀ p q, mayAdmonish p q → equalOffice p q) :
    ¬ mayAdmonish subordinate prelate := fun h => difference (parity subordinate prelate h)

/-- II-II.33.4, arg. 3. The objection treats presuming oneself better as required for correcting a superior and then rules out such an estimate. -/
theorem gregorys_warning_rules_out_correction_if_it_entails_an_unqualified_claim_to_personal_superiority
    {P : Type}
    (claimsSuperior mayCorrect : P → P → Prop)
    (subordinate prelate : P)
    (humility : ¬ claimsSuperior subordinate prelate)
    (interpretation : ∀ p q, mayCorrect p q → claimsSuperior p q) :
    ¬ mayCorrect subordinate prelate := fun h => humility (interpretation subordinate prelate h)

/-- II-II.33.4, s. c.. Augustine’s Rule extends mercy to the superior who is in greater danger. The opposing argument includes fraternal help among the works of mercy. -/
theorem augustines_call_for_mercy_toward_a_superior_in_danger_encompasses_a_fitting_fraternal_help
    {P : Type}
    (danger properOccasionToHelp owedMercy : P → Prop)
    (prelate : P)
    (office : danger prelate)
    (augustine : ∀ p, danger p → owedMercy p)
    (remedy : ∀ p, owedMercy p → properOccasionToHelp p) :
    properOccasionToHelp prelate := remedy prelate (augustine prelate office)

/-- II-II.33.4, ad 1. Aquinas interprets the mountain and ark by the disorder of attacking a superior irreverently. A respectful appeal may fall outside that interpretation. -/
theorem the_typological_reading_restricts_the_prohibited_touch_to_irreverence_or_detraction
    {A : Type}
    (respectful irreverent withinProhibitedType : A → Prop)
    (appeal : A)
    (manner : respectful appeal)
    (respect : ∀ a, respectful a → ¬ irreverent a)
    (reading : ∀ a, withinProhibitedType a → irreverent a) :
    ¬ withinProhibitedType appeal := fun h => respect appeal manner (reading appeal h)

/-- II-II.33.4, ad 2. The reply reads Galatians 2 on public resistance and Colossians 4 on admonishing Archippus. The proof captures the latter case. For the public episode Aquinas also invokes the impending danger to faith. -/
theorem someone_without_equal_office_can_make_the_respectful_appeal_illustrated_by_archippus
    {P : Type}
    (under actsForGood respectful mayAdmonish : P → P → Prop)
    (person superior : P)
    (office : under person superior)
    (care : actsForGood person superior)
    (manner : respectful person superior)
    (correction : ∀ a b, under a b → actsForGood a b → respectful a b → mayAdmonish a b) :
    mayAdmonish person superior := Aquinas.CharityAndCorrection.a_subordinate_can_offer_a_superior_a_respectful_appeal under actsForGood respectful mayAdmonish person superior office care manner correction

/-- II-II.33.4, ad 3. Aquinas distinguishes superiority in some respect from judging oneself better without qualification and interprets the act as giving aid. -/
theorem a_particular_advantage_of_judgment_does_not_imply_global_superiority_over_a_prelate
    {P M : Type}
    (soundIn : P → M → Prop)
    (adviser superior : P)
    (one other : M)
    (caseOfAdvice : soundIn adviser one ∧ ¬ soundIn superior one)
    (reverseCase : soundIn superior other ∧ ¬ soundIn adviser other) :
    ¬ (∀ m, soundIn adviser m → soundIn superior m) ∧ ¬ (∀ m, soundIn superior m → soundIn adviser m) := Aquinas.CorrectionOfficeAndOccasionDisputed.two_people_can_each_have_a_capacity_the_other_lacks_under_different_respects soundIn adviser superior one other caseOfAdvice reverseCase

/-- II-II.33.5, arg. 1. The objector distinguishes an existing fault from an exemption that would remove a present obligation. -/
theorem a_past_fault_does_not_by_itself_cancel_the_precept_in_a_case_where_it_applies
    {P : Type}
    (hasPreviouslySinned ordinarilyBound exempt : P → Prop)
    (adviser : P)
    (fault : hasPreviouslySinned adviser)
    (precept : ordinarilyBound adviser)
    (perseverance : ∀ p, ordinarilyBound p → hasPreviouslySinned p → ¬ exempt p) :
    ordinarilyBound adviser ∧ ¬ exempt adviser := ⟨precept, perseverance adviser precept fault⟩

/-- II-II.33.5, arg. 2. The objector notes that a past fault need not prevent bodily alms and argues from their lesser to the greater worth of spiritual help. -/
theorem the_argument_from_bodily_alms_transfers_a_duty_to_the_higher_work_under_a_ranking_principle
    {W : Type}
    (higherWork : W → W → Prop)
    (permissible : W → Prop)
    (physical spiritual : W)
    (physicalCase : permissible physical)
    (ranking : higherWork spiritual physical)
    (transfer : ∀ a b, higherWork a b → permissible b → permissible a) :
    permissible spiritual := transfer spiritual physical ranking physicalCase

/-- II-II.33.5, arg. 3. The objection applies First John 1 to all possible advisers and considers the universal effect of an unrestricted disqualification. -/
theorem first_johns_universality_of_sin_would_leave_no_adviser_if_every_fault_disqualified
    {P : Type}
    (sinful mayAdvise : P → Prop)
    (john : ∀ p, sinful p)
    (disqualification : ∀ p, sinful p → ¬ mayAdvise p) :
    ¬ (∃ p, mayAdvise p) := fun ⟨p, h⟩ => disqualification p (john p) h

/-- II-II.33.5, s. c.. The opposing argument invokes Isidore and Romans 2 on condemning in another a fault one shares. The proof records the impartial application of a judgment on that fault. -/
theorem romans_applies_the_same_judgment_to_a_person_who_practices_what_they_condemn
    {P F : Type}
    (commits : P → F → Prop)
    (condemnedByOwnRule : P → Prop)
    (speaker other : P)
    (fault : F)
    (both : commits speaker fault ∧ commits other fault)
    (ruleUsed : ∀ p, commits p fault → condemnedByOwnRule p) :
    condemnedByOwnRule speaker ∧ condemnedByOwnRule other := ⟨ruleUsed speaker both.1, ruleUsed other both.2⟩

/-- II-II.33.5, ad arg.. The single reply refers to the answer and its Augustinian advice about shared weakness. It applies the body’s result on a joint invitation to repent. -/
theorem an_adviser_aware_of_sharing_the_fault_can_address_the_call_to_repentance_to_both_people
    {P : Type}
    (needsRepentance invited : P → Prop)
    (speaker hearer : P)
    (ownFault : needsRepentance speaker)
    (othersFault : needsRepentance hearer)
    (invitation : ∀ p, needsRepentance p → invited p) :
    invited speaker ∧ invited hearer := Aquinas.CharityAndCorrection.sharing_a_fault_allows_a_humble_invitation_to_joint_repentance needsRepentance invited speaker hearer ownFault othersFault invitation

/-- II-II.33.6, arg. 1. The objection invokes the care of an unwilling patient and treats fraternal admonition as carrying the analogous duty despite resistance. -/
theorem the_medical_analogy_imposes_continued_fraternal_correction_only_if_the_two_roles_have_the_same_obligation
    {R : Type}
    (boundDespiteResistance : R → Prop)
    (relevantAnalogy : R → R → Prop)
    (physician adviser : R)
    (care : boundDespiteResistance physician)
    (proposedAnalogy : relevantAnalogy physician adviser)
    (transfer : ∀ x y, relevantAnalogy x y → boundDespiteResistance x → boundDespiteResistance y) :
    boundDespiteResistance adviser := transfer physician adviser proposedAnalogy care

/-- II-II.33.6, arg. 2. The objector applies Jerome’s rule against abandonment through scandal to a warning treated as belonging to the truth of life in the proposed circumstances. -/
theorem jeromes_rule_about_the_truth_of_life_is_conclusive_if_the_action_remains_required_in_the_adverse_case
    {A : Type}
    (belongsToRightLife mayOmitForScandal : A → Prop)
    (warning : A)
    (classification : belongsToRightLife warning)
    (jerome : ∀ a, belongsToRightLife a → ¬ mayOmitForScandal a) :
    ¬ mayOmitForScandal warning := jerome warning classification

/-- II-II.33.6, arg. 3. The objection analogizes doing evil for a good result to omitting good to avoid an evil result. The proof makes the additional normative premise explicit. -/
theorem reversing_the_rule_from_romans_requires_a_new_premise_about_omitting_good_to_avoid_harm
    {A : Type}
    (goodInThisCase neglectToAvoidHarm : A → Prop)
    (admonition : A)
    (goodness : goodInThisCase admonition)
    (conversePrinciple : ∀ a, goodInThisCase a → ¬ neglectToAvoidHarm a) :
    ¬ neglectToAvoidHarm admonition := conversePrinciple admonition goodness

/-- II-II.33.6, s. c.. The Gloss interprets Proverbs 9 as concern that the scoffer’s hatred would worsen the fault. The article’s remedy principle makes that forecast relevant. -/
theorem the_gloss_on_proverbs_uses_the_danger_to_the_recipients_good_as_reason_to_withhold_a_counterproductive_warning
    {A : Type}
    (worsens aptForAmendment requiredAsRemedy : A → Prop)
    (warning : A)
    (proverbs : worsens warning)
    (contrary : ∀ a, worsens a → ¬ aptForAmendment a)
    (endRule : ∀ a, requiredAsRemedy a → aptForAmendment a) :
    ¬ requiredAsRemedy warning := Aquinas.CharityAndCorrection.a_remedy_likely_to_worsen_the_fault_fails_its_own_end worsens aptForAmendment requiredAsRemedy warning proverbs contrary endRule

/-- II-II.33.6, ad 1. Aquinas says the objection’s medical example has compulsory authority. His argument distinguishes that role from a simple admonition addressed to a friend. -/
theorem the_historical_medical_analogy_has_a_feature_absent_from_simple_fraternal_advice
    {R : Type}
    (hasCoerciveOffice : R → Prop)
    (roleInAnalogy fraternal : R)
    (historicalAnalogy : hasCoerciveOffice roleInAnalogy)
    (simpleAdvice : ¬ hasCoerciveOffice fraternal) :
    roleInAnalogy ≠ fraternal := fun e => simpleAdvice (e ▸ historicalAnalogy)

/-- II-II.33.6, ad 2. The reply makes fittingness to the end a necessary condition for the act as commanded, and applies it to a forecast of worsening the fault. -/
theorem a_warning_likely_to_defeat_amendment_falls_outside_the_affirmative_precept_as_a_remedy
    {A : Type}
    (worsens aptForAmendment commandedAsRemedy : A → Prop)
    (warning : A)
    (forecast : worsens warning)
    (contrary : ∀ a, worsens a → ¬ aptForAmendment a)
    (norm : ∀ a, commandedAsRemedy a → aptForAmendment a) :
    ¬ commandedAsRemedy warning := Aquinas.CharityAndCorrection.a_remedy_likely_to_worsen_the_fault_fails_its_own_end worsens aptForAmendment commandedAsRemedy warning forecast contrary norm

/-- II-II.33.6, ad 3. Aquinas answers the analogy to Romans by examining the predicate of goodness. A means whose goodness as a remedy derives from amendment fails that predicate in the case considered. -/
theorem omitting_a_means_that_defeats_its_end_need_not_omit_a_good_under_that_description
    {A : Type}
    (frustratesAmendment aptToAmend goodAsRemedy : A → Prop)
    (warning : A)
    (forecast : frustratesAmendment warning)
    (conflict : ∀ a, frustratesAmendment a → ¬ aptToAmend a)
    (derivedGood : ∀ a, goodAsRemedy a → aptToAmend a) :
    ¬ goodAsRemedy warning := fun h => conflict warning forecast (derivedGood warning h)

end Aquinas.RespectFaultAndTheEndOfCorrectionDisputed
