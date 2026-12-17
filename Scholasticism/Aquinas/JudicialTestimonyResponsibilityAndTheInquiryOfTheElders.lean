import Scholasticism.Aquinas.WitnessingConfidenceAndTheMeasureOfEvidenceDisputed
import Scholasticism.Aquinas.CommonUseCommerceAndTheDebtsOfNeighbors

namespace Aquinas.JudicialTestimonyResponsibilityAndTheInquiryOfTheElders

/-- I-II.105.2, arg. 7. The objection assumes that Deuteronomy 17 centralizes every necessary decision. The reply reads it together with the judicial offices in the towns. -/
theorem a_single_remote_tribunal_would_burden_ordinary_judgment_if_all_disputes_had_to_be_referred_to_it
    {C : Type}
    (commonCause : C)
    (needsDecision referred easyAccess : C → Prop)
    (common : needsDecision commonCause)
    (centralization : ∀ c, needsDecision c → referred c)
    (distance : ∀ c, referred c → ¬ easyAccess c) :
    ¬ easyAccess commonCause := distance commonCause (centralization commonCause common)

/-- I-II.105.2, ad 7. Deuteronomy 16 gives local appointments, Deuteronomy 17 recourse for disputed difficult matters. A higher tribunal can be used although an ordinary case is resolved near home. -/
theorem the_local_judges_and_the_reference_of_an_exceptionally_difficult_cause_satisfy_different_needs
    {C : Type}
    (simple disputed : C)
    (locallySettled dividesExperts referred : C → Prop)
    (ordinary : locallySettled simple)
    (hard : dividesExperts disputed)
    (provision : ∀ c, dividesExperts c → referred c)
    (localRule : ∀ c, locallySettled c → ¬ referred c) :
    (locallySettled simple ∧ ¬ referred simple) ∧ referred disputed ∧ simple ≠ disputed := by
  have n := localRule simple ordinary
  have y := provision disputed hard
  exact ⟨⟨ordinary,n⟩,y,fun eq => n (eq ▸ y)⟩

/-- I-II.105.2, arg. 8. First Kings supplies the Naboth instance already proved in the Secunda Secundae. The cited Augustinian exposition of John 8 adds Susanna. The case against a logically infallible plurality leaves a procedural threshold open. -/
theorem the_false_witnesses_against_naboth_and_susanna_disprove_infallibility_even_when_a_procedure_requires_plural_testimony
    {C : Type}
    (naboth susanna : C)
    (paired trueCharge : C → Prop)
    (royalCase : paired naboth)
    (vineyard : ¬ trueCharge naboth)
    (daniel : paired susanna ∧ ¬ trueCharge susanna) :
    ¬ (∀ c, paired c → trueCharge c) ∧ (paired susanna ∧ ¬ trueCharge susanna) := by
  have counter := Aquinas.WitnessingConfidenceAndTheMeasureOfEvidenceDisputed.the_two_witnesses_against_naboth_supply_a_scriptural_counterexample_to_infallibility paired trueCharge naboth royalCase vineyard
  exact ⟨counter,daniel⟩

/-- I-II.105.2, ad 8. Aquinas calls for examination, adequate agreement and attention to grounds of suspicion. The formal example supplies no empirical error rate. Its separate premise admits a fallible conclusion in human judgment. -/
theorem whether_a_judge_may_accept_a_report_and_whether_the_evidence_entails_its_truth_are_distinct_questions
    {C : Type}
    (examined deceptive : C)
    (agreement credible admitted trueReport : C → Prop)
    (hearing : agreement examined ∧ credible examined)
    (procedural : ∀ c, agreement c → credible c → admitted c)
    (falseCase : agreement deceptive ∧ ¬ trueReport deceptive) :
    admitted examined ∧ ¬ (∀ c, agreement c → trueReport c) := ⟨procedural examined hearing.1 hearing.2,fun all => falseCase.2 (all deceptive falseCase.1)⟩

/-- I-II.105.2, arg. 9. Exodus 22 names different multipliers. The objection assumes equal gravity and that the amount of restitution is entirely determined by it. Deuteronomy 25 supplies the proportionality premise in its own setting. -/
theorem fivefold_and_fourfold_restitution_cannot_both_be_read_from_the_same_offense_measure_under_a_single_invariant_rate
    {C : Type}
    (ox sheep : C)
    (gravity tariff : C → Nat)
    (comparison : gravity ox = gravity sheep)
    (rates : tariff ox = 5 ∧ tariff sheep = 4) :
    ¬ (∀ x y, gravity x = gravity y → tariff x = tariff y) := by
  intro uniform
  have equal := uniform ox sheep comparison
  rw [rates.1,rates.2] at equal
  contradiction

/-- I-II.105.2, ad 9. Deuteronomy 22 exempts the victim because her act was involuntary. Leviticus 4 supplies the further case of fault through factual ignorance with a ritual response. The proof distinguishes exemption from an obligation to expiate. -/
theorem wholly_involuntary_action_and_the_expiation_of_a_factual_mistake_are_distinct_mitigations_in_the_reply
    {C : Type}
    (compelled mistaken : C)
    (entirelyInvoluntary factualIgnorance judiciallyPunished expiation owedPenalty : C → Prop)
    (first : entirelyInvoluntary compelled)
    (second : factualIgnorance mistaken)
    (exemption : ∀ c, entirelyInvoluntary c → ¬ owedPenalty c)
    (leviticus : ∀ c, factualIgnorance c → expiation c ∧ ¬ judiciallyPunished c)
    (civil : ∀ c, judiciallyPunished c → owedPenalty c) :
    (¬ owedPenalty compelled ∧ ¬ judiciallyPunished compelled) ∧ (expiation mistaken ∧ ¬ judiciallyPunished mistaken) ∧ ¬ (∀ c, expiation c → judiciallyPunished c) := by
  have n := exemption compelled first
  have m := leviticus mistaken second
  exact ⟨⟨n,fun h => n (civil compelled h)⟩,m,fun all => m.2 (all mistaken m.1)⟩

/-- I-II.105.2, arg. 10. Augustine reports Cicero’s eight genera of penalties in City of God XXI.11. The objection treats exile and servitude as absent; the reply examines whether their absence was total. -/
theorem the_objection_compares_an_eightfold_civil_catalogue_with_six_classes_it_finds_in_the_law
    {K : Type}
    (exile servitude : K)
    (listed foundInExamples : K → Prop)
    (cicero : listed exile ∧ listed servitude)
    (tally : ¬ foundInExamples exile ∧ ¬ foundInExamples servitude)
    (distinct : exile ≠ servitude) :
    (listed exile ∧ ¬ foundInExamples exile) ∧ (listed servitude ∧ ¬ foundInExamples servitude) ∧ exile ≠ servitude ∧ ¬ (∀ k, listed k → foundInExamples k) := ⟨⟨cicero.1,tally.1⟩,⟨cicero.2,tally.2⟩,distinct,fun all => tally.1 (all exile cicero.1)⟩

/-- I-II.105.2, ad 10. Numbers 35 and Deuteronomy 19 provide the refuge for one who caused death without prior hatred. Aquinas distinguishes displacement from home until the high priest’s death from permanent banishment from every place of Israelite worship. -/
theorem residence_in_a_city_of_refuge_can_be_a_particular_exile_without_total_exclusion_from_the_people
    {P : Type}
    (fugitive : P)
    (remainsInPeople awayFromHome mayReturnAfterPriest totallyExcluded : P → Prop)
    (refuge : remainsInPeople fugitive ∧ awayFromHome fugitive)
    (time : mayReturnAfterPriest fugitive)
    (exile : ∀ p, totallyExcluded p → ¬ remainsInPeople p) :
    (awayFromHome fugitive ∧ mayReturnAfterPriest fugitive ∧ ¬ totallyExcluded fugitive) ∧ ¬ (∀ p, awayFromHome p → totallyExcluded p) := by
  have n := fun h => exile fugitive h refuge.1
  exact ⟨⟨refuge.2,time,n⟩,fun all => n (all fugitive refuge.2)⟩

/-- I-II.105.2, arg. 11. The objection applies the rule of personal culpability to the subject upon which the external consequence falls. The reply disputes the identity of those two positions. -/
theorem the_absence_of_moral_fault_in_a_nonrational_animal_defeats_a_retributive_argument_directed_to_that_animal_as_culpable
    {A : Type}
    (animal : A)
    (rational capableOfFault deservesForPersonalFault : A → Prop)
    (beast : ¬ rational animal)
    (agency : ∀ a, capableOfFault a → rational a)
    (liability : ∀ a, deservesForPersonalFault a → capableOfFault a) :
    ¬ capableOfFault animal ∧ ¬ deservesForPersonalFault animal := ⟨fun h => beast (agency animal h),fun h => beast (agency animal (liability animal h))⟩

/-- I-II.105.2, ad 11. The reply treats loss to the owner as a possible sanction for an avoidable omission. It also offers a distinct signification of detestation of the act. -/
theorem prior_notice_can_affect_the_owners_responsibility_although_the_animal_remains_incapable_of_personal_guilt
    {C : Type}
    (forewarned unforeseen : C)
    (priorNotice couldPrevent failedToGuard responsible animalGuilty : C → Prop)
    (known : priorNotice forewarned ∧ failedToGuard forewarned)
    (surprise : ¬ priorNotice unforeseen)
    (warning : ∀ c, priorNotice c → couldPrevent c)
    (omission : ∀ c, couldPrevent c → failedToGuard c → responsible c)
    (brute : ∀ c, ¬ animalGuilty c) :
    (responsible forewarned ∧ ¬ animalGuilty forewarned) ∧ forewarned ≠ unforeseen := by
  exact ⟨⟨omission forewarned (warning forewarned known.1) known.2,brute forewarned⟩,fun eq => surprise (eq ▸ known.1)⟩

/-- I-II.105.2, arg. 12. The objection values the animal and human life unequally and reads the heifer as an adequate payment of the offender’s personal liability. The reply supplies a different purpose. -/
theorem the_rite_for_an_unidentified_killer_fails_as_a_substitution_of_equal_penalties_under_the_valuation_assumed_by_the_objection
    {V : Type}
    (animal humanLife : V)
    (less : V → V → Prop)
    (fullyRepays : V → V → Prop)
    (valuation : less animal humanLife)
    (comparable : ∀ a b, fullyRepays a b → ¬ less a b) :
    ¬ fullyRepays animal humanLife := fun h => comparable animal humanLife h valuation

/-- I-II.105.2, ad 12. Aquinas refers to Maimonides for the literal public inquiry, distinguishes an interpretation of abhorrence, then adds a Christological sense. The procedure is suspended when the case is elucidated, while the offender’s liability remains a distinct question. -/
theorem an_inquiry_that_ceases_on_receiving_information_need_not_itself_pay_or_cancel_the_unidentified_offenders_debt
    {C : Type}
    (identified unresolved : C)
    (culpritNamed continueInquiry owesJustice : C → Prop)
    (report : culpritNamed identified ∧ owesJustice identified)
    (openCase : ¬ culpritNamed unresolved)
    (scope : ∀ c, continueInquiry c ↔ ¬ culpritNamed c) :
    (¬ continueInquiry identified ∧ owesJustice identified) ∧ continueInquiry unresolved ∧ ¬ (∀ c, ¬ continueInquiry c → ¬ owesJustice c) := by
  have closed := fun (h : continueInquiry identified) => (scope identified).1 h report.1
  exact ⟨⟨closed,report.2⟩,(scope unresolved).2 openCase,fun all => all identified closed report.2⟩

end Aquinas.JudicialTestimonyResponsibilityAndTheInquiryOfTheElders
