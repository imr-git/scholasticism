import Scholasticism.Aquinas.TheJudgesActItsGroundsAndItsLimitsDisputed

namespace Aquinas.SuspicionStandardsOfEvidenceAndFavorableInterpretationDisputed

/-- II-II.60.3, arg. 1. The objection equates the uncertainty that belongs to singular contingents with the insufficiency of mere suspicion. -/
theorem requiring_demonstrative_certainty_for_every_licit_judgment_would_exclude_judgments_on_contingent_acts
    {C : Type}
    (contingent demonstrativelyCertain licit : C → Prop)
    (humanCase : C)
    (singularity : contingent humanCase)
    (limit : ∀ c, contingent c → ¬ demonstrativelyCertain c)
    (proposedStandard : ∀ c, licit c → demonstrativelyCertain c) :
    ¬ licit humanCase := fun h => limit humanCase singularity (proposedStandard humanCase h)

/-- II-II.60.3, arg. 2. The objection treats a suspicion remaining in thought as incapable of affecting what is due to another. -/
theorem excluding_every_inward_attitude_from_neighborly_injury_would_exempt_an_inward_suspicion_under_the_objectors_criterion
    {A : Type}
    (staysInward injuresNeighbor illicit : A → Prop)
    (suspicion : A)
    (opinion : staysInward suspicion)
    (exclusion : ∀ a, staysInward a → ¬ injuresNeighbor a)
    (criterion : ∀ a, illicit a → injuresNeighbor a) :
    ¬ illicit suspicion := fun h => exclusion suspicion opinion (criterion suspicion h)

/-- II-II.60.3, arg. 3. The objection combines the Augustinian gloss on unavoidable suspicions with the prior discussion of injustice as mortal in kind. The modeled contrast concerns a first movement lacking full consent. -/
theorem the_unavoidability_of_some_suspicions_conflicts_with_treating_every_first_movement_as_a_deliberate_grave_injustice
    {A : Type}
    (firstSuspicion deliberateGraveWrong : A → Prop)
    (movement : A)
    (gloss : firstSuspicion movement)
    (initial : ¬ deliberateGraveWrong movement) :
    ¬ (∀ a, firstSuspicion a → deliberateGraveWrong a) := fun h => initial (h movement gloss)

/-- II-II.60.3, s. c.. The contrary quotes Chrysostom on Matthew 7. It applies the exclusion to an adverse condemnation from contempt while preserving the possibility of benevolent correction. -/
theorem chrysostoms_reading_of_matthew_distinguishes_correction_in_benevolence_from_contemptuous_condemnation_on_suspicion
    {A : Type}
    (benevolentCorrection contemptuousCondemnation prohibited : A → Prop)
    (advice dismissal : A)
    (instances : benevolentCorrection advice ∧ contemptuousCondemnation dismissal)
    (gloss : ∀ a, contemptuousCondemnation a → prohibited a)
    (correctionAllowed : ¬ prohibited advice) :
    prohibited dismissal ∧ ¬ prohibited advice := ⟨gloss dismissal instances.2, correctionAllowed⟩

/-- II-II.60.3, ad 1. Aquinas contrasts the certainty appropriate to human acts with that of demonstration and gives suitable witnesses as the case. -/
theorem competent_witnesses_can_satisfy_a_standard_for_contingent_human_affairs_without_demonstrative_certainty
    {C : Type}
    (adequatelyAttested practicalCertainty demonstrative : C → Prop)
    (dispute : C)
    (witnesses : adequatelyAttested dispute)
    (evidentiaryRule : ∀ c, adequatelyAttested c → practicalCertainty c)
    (contingent : ¬ demonstrative dispute) :
    practicalCertainty dispute ∧ ¬ demonstrative dispute := ⟨evidentiaryRule dispute witnesses, contingent⟩

/-- II-II.60.3, ad 2. The reply treats unjustified contempt itself as an injury. The earlier analysis applies its requirement of sufficient cause to adverse judgment. -/
theorem a_definitive_adverse_opinion_without_adequate_cause_fails_the_measure_of_respect_due_to_a_neighbor
    {C : Type}
    (adequateCause rightlyAdverse : C → Prop)
    (disputed : C)
    (uncertain : ¬ adequateCause disputed)
    (respect : ∀ c, rightlyAdverse c → adequateCause c) :
    ¬ rightlyAdverse disputed := Aquinas.JusticeAndJudgment.a_doubt_without_sufficient_cause_leaves_an_adverse_interpretation_unwarranted adequateCause rightlyAdverse disputed uncertain respect

/-- II-II.60.3, ad 3. The reply distinguishes the interior act from a verdict externally issued. It applies the former question’s gravity-in-kind argument to the latter where it inflicts injury. -/
theorem turning_suspicion_into_an_external_unjust_verdict_supplies_the_condition_for_direct_injustice_in_the_judicial_act
    {A P : Type}
    (unjust opposedToCharity mortalInKind : A → Prop)
    (harms : A → P → Prop)
    (verdict : A)
    (wrong : unjust verdict)
    (injury : ∀ a, unjust a → ∃ p, harms a p)
    (charity : ∀ a p, harms a p → opposedToCharity a)
    (life : ∀ a, opposedToCharity a → mortalInKind a) :
    mortalInKind verdict := Aquinas.JusticeAndInjustice.injustice_opposes_the_neighbors_good_that_charity_wills unjust opposedToCharity mortalInKind harms verdict wrong injury charity life

/-- II-II.60.4, arg. 1. The objection invokes Ecclesiastes and Genesis to support a comparative frequency claim. The proof states the additional decision criterion explicitly. -/
theorem the_objection_favors_an_adverse_interpretation_only_under_a_rule_of_following_the_more_frequent_outcome
    {C : Type}
    (adverseMoreFrequent preferAdverse : C → Prop)
    (doubtful : C)
    (frequencyClaim : adverseMoreFrequent doubtful)
    (decisionRule : ∀ c, adverseMoreFrequent c → preferAdverse c) :
    preferAdverse doubtful := decisionRule doubtful frequencyClaim

/-- II-II.60.4, arg. 2. The objection joins Augustine’s description of the just evaluator to a definition of any preference for the favorable reading as partiality. -/
theorem impartial_appraisal_would_exclude_a_favorable_reading_if_all_asymmetry_in_personal_judgment_were_bias
    {P : Type}
    (impartial selectsFavorable biased : P → Prop)
    (evaluator : P)
    (augustine : impartial evaluator)
    (proposedMeaning : ∀ p, selectsFavorable p → biased p)
    (incompatibility : ∀ p, impartial p → ¬ biased p) :
    ¬ selectsFavorable evaluator := fun h => incompatibility evaluator augustine (proposedMeaning evaluator h)

/-- II-II.60.4, arg. 3. The objection appeals to loving one’s neighbor as oneself and transfers self-examination to determination of another’s conduct. -/
theorem job_on_fear_of_ones_own_works_supports_adverse_judgment_of_ones_neighbor_only_if_the_two_attitudes_have_the_same_function
    {C : Type}
    (selfPrecaution adverseDeterminationOfOther : C → Prop)
    (doubt : C)
    (job : selfPrecaution doubt)
    (transfer : ∀ c, selfPrecaution c → adverseDeterminationOfOther c) :
    adverseDeterminationOfOther doubt := transfer doubt job

/-- II-II.60.4, s. c.. The contrary cites the gloss on the non-eater judging the eater. The model states the case under doubt between available interpretations. -/
theorem the_gloss_on_romans_fourteen_applies_a_favorable_presumption_to_the_doubtful_dietary_practice_of_another
    {C : Type}
    (doubtful favorableReadingDue : C → Prop)
    (eating : C)
    (disputedPractice : doubtful eating)
    (gloss : ∀ c, doubtful c → favorableReadingDue c) :
    favorableReadingDue eating := gloss eating disputedPractice

inductive DoubtPolicy where
  | favorPerson | presumeAgainst

def errorCount (good bad : Nat) : DoubtPolicy → Nat
  | .favorPerson => bad
  | .presumeAgainst => good

def wrongfulImputations (good : Nat) : DoubtPolicy → Nat
  | .favorPerson => 0
  | .presumeAgainst => good

/-- II-II.60.4, ad 1. The illustrative counts separate factual errors and wrongful imputations. -/
theorem a_rarer_false_adverse_verdict_can_wrong_someone_even_when_favorable_errors_are_more_frequent :
    errorCount 1 3 .presumeAgainst < errorCount 1 3 .favorPerson ∧
    wrongfulImputations 1 .favorPerson < wrongfulImputations 1 .presumeAgainst := by decide

/-- II-II.60.4, ad 2. Aquinas distinguishes the intellectual interest in truth about things from the additional interest of the person held in esteem or contempt. -/
theorem two_factually_mistaken_opinions_can_differ_in_the_injury_to_the_person_judged
    {A : Type}
    (mistaken treatsWithContempt : A → Prop)
    (generous adverse : A)
    (errors : mistaken generous ∧ mistaken adverse)
    (personalConsequences : ¬ treatsWithContempt generous ∧ treatsWithContempt adverse) :
    (mistaken generous ∧ mistaken adverse) ∧ generous ≠ adverse := ⟨errors, fun h => personalConsequences.1 (h ▸ personalConsequences.2)⟩

/-- II-II.60.4, ad 3. Aquinas allows a more cautious provisional supposition when choosing a remedy. If the remedy covers the greater and hence the lesser case, this use of the supposition requires no definitive adverse judgment. -/
theorem provision_for_a_more_serious_possibility_does_not_amount_to_an_adverse_finding_about_a_person
    {R : Type}
    (coversGreater coversLesser adverseFinding : R → Prop)
    (remedy : R)
    (precaution : coversGreater remedy)
    (monotonicity : ∀ r, coversGreater r → coversLesser r)
    (provisional : ¬ adverseFinding remedy) :
    coversLesser remedy ∧ ¬ adverseFinding remedy := ⟨monotonicity remedy precaution, provisional⟩

end Aquinas.SuspicionStandardsOfEvidenceAndFavorableInterpretationDisputed
