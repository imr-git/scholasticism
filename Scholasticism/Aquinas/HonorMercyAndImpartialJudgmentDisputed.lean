import Scholasticism.Aquinas.RelevantQualificationsAndStewardshipOfOfficeDisputed

namespace Aquinas.HonorMercyAndImpartialJudgmentDisputed

/-- II-II.63.3, arg. 1. The objector adduces the honor of office and the commandment concerning parents in Exodus 20. This tests the claim that all honor attests the person’s own virtue. -/
theorem honor_shown_to_a_parent_or_official_without_personal_virtue_challenges_an_unqualified_personal_virtue_test
    {P : Type}
    (honorDue personallyVirtuous : P → Prop)
    (official : P)
    (office : honorDue official)
    (personalFault : ¬ personallyVirtuous official) :
    ¬ (∀ p, honorDue p → personallyVirtuous p) := fun h => personalFault (h official office)

/-- II-II.63.3, arg. 2. The objection combines Leviticus 19 on honoring age with the elders in Daniel 13, exhibiting why sign and virtue do not coincide universally. -/
theorem the_scriptural_example_of_an_unjust_elder_shows_that_age_is_a_fallible_sign_of_virtue
    {P : Type}
    (elder personallyVirtuous : P → Prop)
    (person : P)
    (daniel : elder person ∧ ¬ personallyVirtuous person) :
    ¬ (∀ p, elder p → personallyVirtuous p) := fun h => daniel.2 (h person daniel.1)

/-- II-II.63.3, arg. 3. The objector invokes Augustine’s question about customary seating and Gregory’s distinction between honoring wealth and honoring the divine image. -/
theorem the_appeal_to_the_common_seating_custom_in_james_requires_more_than_frequency_to_make_wealth_a_proper_ground_of_honor
    {A : Type}
    (customary honorsWealthAlone appropriate : A → Prop)
    (seating : A)
    (practice : customary seating ∧ honorsWealthAlone seating)
    (proposedRule : ∀ a, customary a → appropriate a) :
    ∃ a, honorsWealthAlone a ∧ appropriate a := ⟨seating, practice.2, proposedRule seating practice.1⟩

/-- II-II.63.3, s. c.. The contrary cites the gloss on James 2. The article-level distinction separates honor of public office from the irrelevant ground of riches alone. -/
theorem honor_for_wealth_alone_fails_the_test_of_a_relevant_ground_in_the_gloss_on_james
    {G : Type}
    (relevantGround : G → Prop)
    (office wealthAlone : G)
    (publicService : relevantGround office)
    (mereRiches : ¬ relevantGround wealthAlone) :
    office ≠ wealthAlone := Aquinas.JusticeAndPartiality.honor_due_to_a_public_office_can_differ_from_favor_for_personal_wealth relevantGround office wealthAlone publicService mereRiches

/-- II-II.63.3, ad arg.. The shared reply returns to the body. Aquinas distinguishes honor given on account of a represented office or common good from honor attesting the individual’s own virtue. -/
theorem office_can_ground_a_sign_of_honor_without_attesting_the_holders_personal_moral_excellence
    {P : Type}
    (representsOffice receivesHonor personallyVirtuous : P → Prop)
    (holder : P)
    (office : representsOffice holder)
    (sign : ∀ p, representsOffice p → receivesHonor p)
    (defect : ¬ personallyVirtuous holder) :
    receivesHonor holder ∧ ¬ personallyVirtuous holder := ⟨sign holder office, defect⟩

/-- II-II.63.4, arg. 1. The objection treats the matter of some judgments as exhaustive of all formal accounts under which judgments can be assessed. -/
theorem placing_every_judgment_exclusively_under_commutative_justice_would_preclude_assessing_its_distributive_form
    {J : Type}
    (commutativeMatter distributiveForm : J → Prop)
    (finding : J)
    (matter : commutativeMatter finding)
    (exclusivity : ∀ j, commutativeMatter j → ¬ distributiveForm j) :
    ¬ distributiveForm finding := exclusivity finding matter

/-- II-II.63.4, arg. 2. The objection notes a historical difference in penalties according to the person injured. The earlier commutative calculation gives the precise variation that the objection claims. -/
theorem different_amounts_assessed_for_different_injuries_can_follow_one_compensatory_standard
    {C : Type}
    (amountDue paid : C → Nat)
    (first second : C)
    (distinctAmounts : amountDue first ≠ amountDue second)
    (firstSettled : paid first = amountDue first)
    (secondSettled : paid second = amountDue second) :
    paid first ≠ paid second := Aquinas.TheTwoDirectionsAndMeasuresOfParticularJusticeDisputed.a_personal_condition_can_change_the_amount_of_a_claim_while_the_rule_of_equal_recompense_stays_fixed amountDue paid first second distinctAmounts firstSettled secondSettled

/-- II-II.63.4, arg. 3. The objection reads Sirach 4 as enjoining mercy in judgment, then assumes every such act of mercy gives the poorer party an advantage on the merits. -/
theorem the_objection_from_sirach_requires_mercy_to_an_orphan_to_count_as_preference_in_the_merits_of_the_case
    {A : Type}
    (mercyInCourt givesMeritsAdvantage : A → Prop)
    (assistance : A)
    (sirach : mercyInCourt assistance)
    (proposedInference : ∀ a, mercyInCourt a → givesMeritsAdvantage a) :
    givesMeritsAdvantage assistance := proposedInference assistance sirach

/-- II-II.63.4, s. c.. The contrary cites Proverbs 18. The article-level argument shows why a determination favoring irrelevant identity fails justice in the cause. -/
theorem the_proverb_against_respect_of_persons_applies_to_a_finding_that_favors_irrelevant_identity_over_equal_claims
    {C : Type}
    (irrelevantFavor preservesEquality justFinding : C → Prop)
    (caseInPoint : C)
    (favor : irrelevantFavor caseInPoint)
    (distortion : ∀ c, irrelevantFavor c → ¬ preservesEquality c)
    (justice : ∀ c, justFinding c → preservesEquality c) :
    ¬ justFinding caseInPoint := Aquinas.JusticeAndPartiality.a_finding_based_on_irrelevant_identity_fails_equal_judgment irrelevantFavor preservesEquality justFinding caseInPoint favor distortion justice

/-- II-II.63.4, ad 1. Aquinas distinguishes the matter decided from the judicial ordering of what one litigant must give to another. The two descriptions can hold of a single finding. -/
theorem a_judgment_on_commutative_restitution_can_itself_order_an_award_between_litigants
    {J P : Type}
    (decidesRestitution : J → Prop)
    (givesAwardTo : J → P → Prop)
    (debtor creditor : P)
    (verdict : J)
    (subjectMatter : decidesRestitution verdict)
    (order : givesAwardTo verdict creditor)
    (distinctParties : debtor ≠ creditor) :
    ∃ j p, decidesRestitution j ∧ givesAwardTo j p ∧ debtor ≠ p := ⟨verdict, creditor, subjectMatter, order, distinctParties⟩

/-- II-II.63.4, ad 2. The reply refers back to the difference in the matter of the injury. The result attributes different measures to that relevant difference under the stated criterion. -/
theorem a_relevant_difference_in_the_assessed_injury_can_explain_different_rulings_under_one_impartial_rule
    {I R D : Type}
    (relation : I → R)
    (redress : R → D)
    (first second : I)
    (differentRelations : relation first ≠ relation second)
    (distinguishes : ∀ r s, redress r = redress s → r = s) :
    redress (relation first) ≠ redress (relation second) := Aquinas.PassionExternalOperationAndEqualityDisputed.applying_one_rule_to_different_objective_relations_can_yield_different_measures_of_redress relation redress first second differentRelations distinguishes

/-- II-II.63.4, ad 3. Aquinas reads Sirach 4 with Exodus 23. Helping a poor litigant is bounded by the requirement of preserving justice in the ruling. -/
theorem sirachian_assistance_to_a_poor_litigant_may_be_given_within_the_limit_of_justice_stated_in_exodus
    {A : Type}
    (assistsPoor prejudicesJustice allowedInCourt : A → Prop)
    (favor assistance : A)
    (wrongfulFavor : prejudicesJustice favor)
    (limit : ∀ a, allowedInCourt a → ¬ prejudicesJustice a)
    (permittedHelp : assistsPoor assistance ∧ allowedInCourt assistance) :
    (assistsPoor assistance ∧ allowedInCourt assistance) ∧ ¬ allowedInCourt favor := ⟨permittedHelp, fun h => limit favor h wrongfulFavor⟩

end Aquinas.HonorMercyAndImpartialJudgmentDisputed
