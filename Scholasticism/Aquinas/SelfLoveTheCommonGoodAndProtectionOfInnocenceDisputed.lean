import Scholasticism.Aquinas.PublicJudgmentAndTheLimitsOfEcclesialOfficeDisputed

namespace Aquinas.SelfLoveTheCommonGoodAndProtectionOfInnocenceDisputed

/-- II-II.64.5, arg. 1. The objection extends the Aristotelian denial of strict injustice to oneself to the whole moral assessment. The earlier analysis proves the narrower relational proposition. -/
theorem excluding_strict_injustice_to_oneself_does_not_exhaust_aquinas_distinct_question_about_charity_toward_oneself
    {P : Type}
    (strictJustice : P → P → Prop)
    (person : P)
    (alterity : ∀ x y, strictJustice x y → x ≠ y) :
    ¬ strictJustice person person := Aquinas.RightLawAndRelationsBetweenPersonsDisputed.giving_oneself_what_one_already_has_lacks_the_distinct_other_required_by_the_strict_relational_case strictJustice person alterity

/-- II-II.64.5, arg. 2. The objection assigns both descriptions to one person. The proof isolates their conjunction without importing jurisdiction over the official’s own cause. -/
theorem holding_public_office_and_being_subject_to_judgment_do_not_settle_jurisdiction_over_ones_own_case
    {P : Type}
    (holdsOffice answerable mayJudgeOwn : P → Prop)
    (official : P)
    (roles : holdsOffice official ∧ answerable official)
    (recusal : ¬ mayJudgeOwn official) :
    ¬ (∀ p, holdsOffice p → answerable p → mayJudgeOwn p) := fun h => recusal (h official roles.1 roles.2)

/-- II-II.64.5, arg. 3. The objection applies a general lesser-risk principle. The selected inference identifies why the conclusion cannot establish its own comparative premise. -/
theorem the_lesser_danger_analogy_depends_on_a_prior_comparison_of_the_alternatives
    {C : Type}
    (lessSerious justifiedByLesserRisk : C → Prop)
    (caseInPoint : C)
    (criterion : ∀ c, justifiedByLesserRisk c → lessSerious c)
    (failedComparison : ¬ lessSerious caseInPoint) :
    ¬ justifiedByLesserRisk caseInPoint := fun h => failedComparison (criterion caseInPoint h)

/-- II-II.64.5, arg. 4. The objection juxtaposes Judges 16 with Hebrews 11. The distinction of praising a figure and appraising a deed prevents drawing a general present rule from inclusion in the catalogue. -/
theorem the_citation_of_samson_in_hebrews_does_not_by_itself_approve_every_deed_in_the_judges_narrative
    {P E : Type}
    (praised : P → Prop)
    (attributed : E → P → Prop)
    (approved : E → Prop)
    (figure : P)
    (episode : E)
    (hebrews : praised figure)
    (judges : attributed episode figure)
    (distinctAppraisal : ¬ approved episode) :
    ¬ (∀ p e, praised p → attributed e p → approved e) := fun h => distinctAppraisal (h figure episode hebrews judges)

/-- II-II.64.5, arg. 5. The objection refers to Razias in Second Maccabees. The inference requires that narrative language about apparent courage settle the formal judgment of virtue; the reply disputes this. -/
theorem a_narrators_description_and_the_criterion_of_the_virtue_of_fortitude_must_be_connected_by_a_further_premise
    {A : Type}
    (describedAsBrave genuinelyCourageous : A → Prop)
    (episode : A)
    (narration : describedAsBrave episode)
    (moralAssessment : ¬ genuinelyCourageous episode) :
    ¬ (∀ a, describedAsBrave a → genuinelyCourageous a) := fun h => moralAssessment (h episode narration)

/-- II-II.64.5, s. c.. The contrary reads the prohibition as protecting human life. The agent also falls in its class of human referents. -/
theorem augustines_human_scope_for_the_commandment_includes_the_person_who_receives_the_command
    {P : Type}
    (human protectedByPrecept : P → Prop)
    (agent : P)
    (personhood : human agent)
    (augustine : ∀ p, human p → protectedByPrecept p) :
    protectedByPrecept agent := augustine agent personhood

/-- II-II.64.5, ad 1. Aquinas distinguishes self-directed charity from the justice owed to the community and to God. The earlier result identifies the person’s shared good with a community to which that person belongs. -/
theorem a_persons_own_good_and_the_good_of_the_community_supply_distinct_relations_in_aquinas_answer
    {P C : Type}
    (memberOf lifeContributesTo : P → C → Prop)
    (person : P)
    (community : C)
    (membership : memberOf person community)
    (commonGood : ∀ p c, memberOf p c → lifeContributesTo p c) :
    ∃ c, memberOf person c ∧ lifeContributesTo person c := Aquinas.JusticeAndLife.the_preservation_of_one_members_life_is_also_a_good_of_the_community memberOf lifeContributesTo person community membership commonGood

/-- II-II.64.5, ad 2. Aquinas’s response is juridical. A public office does not make its holder the judge of the holder’s own case. -/
theorem the_requirement_of_another_judge_excludes_even_an_official_from_judging_the_officials_own_cause
    {P : Type}
    (competentJudge : P → P → Prop)
    (official : P)
    (separation : ∀ judge party, competentJudge judge party → judge ≠ party) :
    ¬ competentJudge official official := fun h => separation official official h rfl

/-- II-II.64.5, ad 3. Among several responses Aquinas states that a woman subjected to violence without consent incurs no fault thereby. The proof applies only to attributing the assailant’s wrong to the victim. -/
theorem an_assault_without_the_victims_consent_cannot_supply_a_ground_of_moral_fault_in_the_victim
    {P : Type}
    (assents responsibleForAssailantsWrong : P → Prop)
    (victim : P)
    (absenceOfConsent : ¬ assents victim)
    (imputation : ∀ p, responsibleForAssailantsWrong p → assents p) :
    ¬ responsibleForAssailantsWrong victim := fun h => absenceOfConsent (imputation victim h)

/-- II-II.64.5, ad 4. Aquinas repeats Augustine’s interpretation of Samson as exceptional. Its claim about this one narrative does not authorize generalization to a second case. -/
theorem an_exceptional_interpretation_of_a_scriptural_episode_does_not_supply_a_universal_rule_for_other_readers
    {E : Type}
    (exceptionAttributed ordinaryCase : E → Prop)
    (episode comparison : E)
    (augustine : exceptionAttributed episode)
    (boundary : ordinaryCase comparison ∧ ¬ exceptionAttributed comparison) :
    exceptionAttributed episode ∧ ¬ (∀ e, ordinaryCase e → exceptionAttributed e) := ⟨augustine, fun h => boundary.2 (h comparison boundary.1)⟩

/-- II-II.64.5, ad 5. The reply distinguishes appearance from the virtue’s perseverance for a good end. The proof concerns Aquinas’s interpretation of a narrative and makes no inference about the character of a person in distress. -/
theorem a_description_of_apparent_courage_does_not_establish_the_formal_end_of_fortitude
    {A : Type}
    (appearsCourageous perseveresForGood exemplifiesVirtue : A → Prop)
    (narrativeAct : A)
    (appearance : appearsCourageous narrativeAct)
    (interpretation : ¬ perseveresForGood narrativeAct)
    (formalEnd : ∀ a, exemplifiesVirtue a → perseveresForGood a) :
    appearsCourageous narrativeAct ∧ ¬ exemplifiesVirtue narrativeAct := ⟨appearance, fun h => interpretation (formalEnd narrativeAct h)⟩

/-- II-II.64.6, arg. 1. The objection juxtaposes Sirach on fear of God with Abraham’s praise. The proof distinguishes the predicate actually praised from the unrestricted norm the objection would infer. -/
theorem praise_for_abrahams_fear_of_god_is_distinct_from_a_universal_precept_about_the_deed_proposed_in_genesis
    {A : Type}
    (signalOfFear generalPrecept : A → Prop)
    (episode : A)
    (genesis : signalOfFear episode)
    (limit : ¬ generalPrecept episode) :
    ¬ (∀ a, signalOfFear a → generalPrecept a) := fun h => limit (h episode genesis)

/-- II-II.64.6, arg. 2. The objection assesses injury by an asserted later heavenly good. The reply insists that an incidental good does not determine the act’s moral object. -/
theorem an_unintended_benefit_to_a_victim_does_not_establish_the_justice_of_the_act_that_injured_the_person
    {A : Type}
    (laterGood intrinsicallyJust : A → Prop)
    (injury : A)
    (furtherEffect : laterGood injury)
    (wrongInItself : ¬ intrinsicallyJust injury) :
    ¬ (∀ a, laterGood a → intrinsicallyJust a) := fun h => wrongInItself (h injury furtherEffect)

/-- II-II.64.6, arg. 3. The objection raises the conflict between evidence before the court and other knowledge of innocence. The model separates the public allegation from guilt. -/
theorem an_appearance_of_guilt_created_by_false_witnesses_can_diverge_from_the_innocent_persons_actual_condition
    {P : Type}
    (allegedGuilty guilty : P → Prop)
    (innocentPerson : P)
    (falseTestimony : allegedGuilty innocentPerson ∧ ¬ guilty innocentPerson) :
    ¬ (∀ p, allegedGuilty p → guilty p) := fun h => falseTestimony.2 (h innocentPerson falseTestimony.1)

/-- II-II.64.6, s. c.. The contrary cites Exodus 23. Aquinas’s prior protection of innocence identifies the narrow consequence for the attribution of personal guilt. -/
theorem exoduss_protection_of_the_innocent_excludes_treating_an_innocent_person_as_personally_culpable
    {P : Type}
    (innocent guilty treatedAsCulpableWithJustice : P → Prop)
    (person : P)
    (innocence : innocent person)
    (exclusion : ∀ p, innocent p → ¬ guilty p)
    (fairness : ∀ p, treatedAsCulpableWithJustice p → guilty p) :
    ¬ treatedAsCulpableWithJustice person := Aquinas.JusticeAndLife.innocence_excludes_the_claim_of_personal_culpability innocent guilty treatedAsCulpableWithJustice person innocence exclusion fairness

/-- II-II.64.6, ad 1. The reply’s account of Abraham refers the claim to an exceptional scriptural narrative and a theological premise about divine dominion. The theorem separates this source attribution from an independent human prerogative. -/
theorem aquinas_attributes_the_genesis_narrative_to_divine_dominion_and_distinguishes_the_human_agent_from_its_source
    {P : Type}
    (attributedDivineSource independentHumanTitle : P → Prop)
    (agent : P)
    (narrative : attributedDivineSource agent)
    (dependence : ∀ p, attributedDivineSource p → ¬ independentHumanTitle p) :
    ¬ independentHumanTitle agent := dependence agent narrative

/-- II-II.64.6, ad 2. The reply distinguishes the direct harm to the just person and community from a further good attributed to God. The distinction concerns causal and intentional descriptions. -/
theorem an_unintended_further_good_cannot_be_inferred_to_be_the_moral_object_merely_because_it_follows_the_act
    {A E : Type}
    (causes intends : A → E → Prop)
    (act : A)
    (intended incidental : E)
    (one : causes act intended)
    (other : causes act incidental)
    (purpose : intends act intended)
    (besideIntention : ¬ intends act incidental) :
    (∃ e, causes act e ∧ intends act e) ∧ (∃ e, causes act e ∧ ¬ intends act e) := Aquinas.JusticeAndLife.two_effects_of_one_act_need_not_share_the_same_intention causes intends act intended incidental one other purpose besideIntention

/-- II-II.64.6, ad 3. Aquinas invokes Daniel’s examination of witnesses, recourse to a higher judge and the minister’s duty to decline a manifestly unjust sentence. The theorem isolates this last restriction. -/
theorem a_manifestly_unjust_sentence_fails_the_condition_under_which_a_minister_can_owe_obedience_to_it
    {J : Type}
    (manifestInjustice mayDemandObedience : J → Prop)
    (finding : J)
    (injustice : manifestInjustice finding)
    (protection : ∀ j, mayDemandObedience j → ¬ manifestInjustice j) :
    ¬ mayDemandObedience finding := fun h => protection finding h injustice

end Aquinas.SelfLoveTheCommonGoodAndProtectionOfInnocenceDisputed
