import Scholasticism.Aquinas.WrittenLawEquityAndPublicJurisdictionDisputed
import Scholasticism.Aquinas.JusticeAndProportion

namespace Aquinas.TheTwoDirectionsAndMeasuresOfParticularJusticeDisputed

/-- II-II.61.1, arg. 1. The objector worries about depletion of the common stock and quotes Cicero on habitual expectations. The proof traces the objection from depletion and resulting harm. -/
theorem an_exhaustive_distribution_that_harmed_the_community_would_fail_the_common_good_condition_assumed_in_the_objection
    {A : Type}
    (exhaustsStock harmsCommunity just : A → Prop)
    (allotment : A)
    (depletion : exhaustsStock allotment)
    (fiscalPremise : ∀ a, exhaustsStock a → harmsCommunity a)
    (criterion : ∀ a, just a → ¬ harmsCommunity a) :
    ¬ just allotment := fun h => criterion allotment h (fiscalPremise allotment depletion)

/-- II-II.61.1, arg. 2. The objector reasons that the individual acquires private title through distribution and therefore lacked any antecedent claim. -/
theorem the_objection_to_distribution_as_rendering_a_due_identifies_all_entitlement_with_prior_private_title
    {A : Type}
    (priorPrivateTitle rendersDue : A → Prop)
    (allotment : A)
    (commonStock : ¬ priorPrivateTitle allotment)
    (proposedGround : ∀ a, rendersDue a → priorPrivateTitle a) :
    ¬ rendersDue allotment := fun h => commonStock (proposedGround allotment h)

/-- II-II.61.1, arg. 3. The objection moves from restriction of distributing public goods to restriction of possessing the virtue. -/
theorem requiring_each_possessor_of_distributive_justice_to_hold_the_distributing_office_would_exclude_subjects_from_the_virtue
    {P : Type}
    (possessesVirtue distributes presides : P → Prop)
    (subjectPerson : P)
    (firstStep : ∀ p, possessesVirtue p → distributes p)
    (office : ∀ p, distributes p → presides p)
    (standing : ¬ presides subjectPerson) :
    ¬ possessesVirtue subjectPerson := fun h => standing (office subjectPerson (firstStep subjectPerson h))

/-- II-II.61.1, arg. 4. The objection treats use of common goods as sufficient for the classification, without considering the direction of the act. -/
theorem assigning_every_use_of_common_goods_to_legal_justice_would_absorb_the_distributive_act_under_that_rule
    {A : Type}
    (distributesFromCommon concernsCommon legalJustice : A → Prop)
    (deed : A)
    (allocation : distributesFromCommon deed)
    (sourceOfGoods : ∀ a, distributesFromCommon a → concernsCommon a)
    (criterion : ∀ a, concernsCommon a → legalJustice a) :
    legalJustice deed := criterion deed (sourceOfGoods deed allocation)

/-- II-II.61.1, arg. 5. The objection takes the difference of one and many recipients to exhaust the difference between distribution and exchange. -/
theorem identifying_the_number_of_recipients_as_the_only_difference_would_leave_the_two_species_undistinguished
    {A R : Type}
    (formOfDebt : A → R)
    (distribution exchange : A)
    (numericOnly : formOfDebt distribution = formOfDebt exchange) :
    ¬ (formOfDebt distribution ≠ formOfDebt exchange) := fun h => h numericOnly

/-- II-II.61.1, s. c.. The contrary invokes the Ethics on distribution and exchange. The preceding article-level proposition distinguishes these orders through their different origins. -/
theorem aristotles_two_directive_offices_differ_by_whether_their_source_is_the_common_stock_or_a_private_holding
    {R G : Type}
    (origin : R → G)
    (distribution exchange : R)
    (commonStock privateHolding : G)
    (whole : origin distribution = commonStock)
    (part : origin exchange = privateHolding)
    (distinction : commonStock ≠ privateHolding) :
    distribution ≠ exchange := Aquinas.JusticeAndProportion.distribution_and_exchange_have_different_directions_between_part_and_whole origin distribution exchange commonStock privateHolding whole part distinction

/-- II-II.61.1, ad 1. The amount available for distribution excludes the reserve. -/
theorem a_moderate_distribution_can_preserve_a_required_reserve_of_common_goods
    (stock reserve distributed : Nat) (funded : reserve ≤ stock)
    (moderation : distributed ≤ stock - reserve) :
    reserve ≤ stock - distributed := by omega

/-- II-II.61.1, ad 2. Aquinas appeals to the member as part of the community. A right to a share provides a ground for rendering something due before the person owns the very goods received. -/
theorem a_members_claim_on_the_common_stock_can_precede_private_title_to_the_particular_goods_allotted
    {P G : Type}
    (member : P → Prop)
    (shareDue privateTitle : P → G → Prop)
    (participant : P)
    (goods : G)
    (membership : member participant)
    (apportionment : ∀ p, member p → shareDue p goods)
    (commonHolding : ¬ privateTitle participant goods) :
    shareDue participant goods ∧ ¬ privateTitle participant goods := ⟨apportionment participant membership, commonHolding⟩

/-- II-II.61.1, ad 3. Aquinas distinguishes the distributing official from the receiving subject who accepts a just share. The extension to household control is a further case in the reply. -/
theorem acceptance_of_a_just_share_can_belong_to_someone_who_lacks_the_public_office_of_distributing
    {P : Type}
    (acceptsFairShare distributesPublicly holdsOffice : P → Prop)
    (recipient : P)
    (acceptance : acceptsFairShare recipient)
    (privateStanding : ¬ holdsOffice recipient)
    (authority : ∀ p, distributesPublicly p → holdsOffice p) :
    acceptsFairShare recipient ∧ ¬ distributesPublicly recipient := ⟨acceptance, fun h => privateStanding (authority recipient h)⟩

/-- II-II.61.1, ad 4. Aquinas distinguishes legal justice moving from a person toward the common good and distribution of that good toward a person. The terminus differentiates the two directions. -/
theorem reversing_the_order_between_a_person_and_the_common_good_changes_the_endpoint_of_the_direction
    {A G : Type}
    (endOf : A → G)
    (legalAct distributiveAct : A)
    (commonGood personalShare : G)
    (legalTerm : endOf legalAct = commonGood)
    (distributiveTerm : endOf distributiveAct = personalShare)
    (endpoints : commonGood ≠ personalShare) :
    legalAct ≠ distributiveAct := fun h => endpoints (legalTerm.symm.trans ((congrArg endOf h).trans distributiveTerm))

/-- II-II.61.1, ad 5. Aquinas contrasts the due arising from a common stock with a personal due. Two acts with the same recipient count can differ in that ground. -/
theorem the_number_of_recipients_cannot_by_itself_determine_the_ground_on_which_a_share_or_repayment_is_due
    {A D : Type}
    (recipients : A → Nat)
    (groundOfDebt : A → D)
    (share repayment : A)
    (sameCount : recipients share = recipients repayment)
    (differentGround : groundOfDebt share ≠ groundOfDebt repayment) :
    ¬ (∀ a b, recipients a = recipients b → groundOfDebt a = groundOfDebt b) := fun h => differentGround (h share repayment sameCount)

/-- II-II.61.2, arg. 1. The objector extends an analogy with the parts of temperance and fortitude to both forms of particular justice. -/
theorem a_common_genus_would_force_one_measure_only_if_all_its_species_had_to_fix_the_mean_in_the_same_way
    {V G M : Type}
    (genusOf : V → G)
    (measureOf : V → M)
    (distribution exchange : V)
    (commonGenus : genusOf distribution = genusOf exchange)
    (analogy : ∀ v w, genusOf v = genusOf w → measureOf v = measureOf w) :
    measureOf distribution = measureOf exchange := analogy distribution exchange commonGenus

/-- II-II.61.2, arg. 2. The objection transfers unity of the moral form to unity of the computation of the mean. -/
theorem identifying_the_form_of_a_virtue_with_one_formula_for_its_mean_would_rule_out_diverse_formulas_within_justice
    {V F M : Type}
    (formOf : V → F)
    (measureOf : V → M)
    (distribution exchange : V)
    (commonForm : formOf distribution = formOf exchange)
    (calculation : ∀ v w, formOf v = formOf w → measureOf v = measureOf w) :
    measureOf distribution = measureOf exchange := calculation distribution exchange commonForm

/-- II-II.61.2, arg. 3. The historical example concerns variation in the social relation involved in an injury. The earlier distinction supplies variation in objective measures without identifying the two formulas. -/
theorem an_objective_measure_that_varies_with_a_personal_relation_is_compatible_with_an_equalizing_rule_in_the_case
    {I R D : Type}
    (relation : I → R)
    (redress : R → D)
    (first second : I)
    (differentRelations : relation first ≠ relation second)
    (distinguishes : ∀ r s, redress r = redress s → r = s) :
    redress (relation first) ≠ redress (relation second) := Aquinas.PassionExternalOperationAndEqualityDisputed.applying_one_rule_to_different_objective_relations_can_yield_different_measures_of_redress relation redress first second differentRelations distinguishes

/-- II-II.61.2, s. c. The comparison is stated in the numbers used in the body. -/
theorem the_six_to_four_and_three_to_two_ratios_agree_despite_different_arithmetic_differences :
    Aquinas.JusticeAndProportion.Proportionate 3 2 6 4 ∧ (6 : Nat) - 4 ≠ 3 - 2 := by
  simp [Aquinas.JusticeAndProportion.Proportionate]

/-- II-II.61.2, ad 1. Aquinas distinguishes the diversity of exterior measures from a merely agent-relative mean, retaining rational determination in each case. -/
theorem an_external_mean_can_vary_with_the_kind_of_relation_despite_the_universal_requirement_of_reasoned_measure
    {A M : Type}
    (accordsWithReason : A → Prop)
    (exteriorMeasure : A → M)
    (allotment repayment : A)
    (rational : accordsWithReason allotment ∧ accordsWithReason repayment)
    (measureDiffers : exteriorMeasure allotment ≠ exteriorMeasure repayment) :
    accordsWithReason allotment ∧ accordsWithReason repayment ∧ allotment ≠ repayment := ⟨rational.1, rational.2, fun h => measureDiffers (congrArg exteriorMeasure h)⟩

/-- II-II.61.2, ad 2. Construct a pair of shares in the same ratio as the two weights. -/
theorem multiplying_both_distributive_shares_by_the_same_factor_preserves_the_shape_of_their_equality
    (weightA weightB scale : Nat) :
    Aquinas.JusticeAndProportion.Proportionate weightA weightB (scale * weightA) (scale * weightB) := by
  unfold Aquinas.JusticeAndProportion.Proportionate
  simp only [Nat.mul_assoc, Nat.mul_comm weightA weightB]

/-- II-II.61.2, ad 3. Aquinas assigns differences in persons to the assessed magnitude of the injury in a commutative case. The model separates the assessment from the subsequent repayment. -/
theorem a_personal_condition_can_change_the_amount_of_a_claim_while_the_rule_of_equal_recompense_stays_fixed
    {C : Type}
    (amountDue paid : C → Nat)
    (first second : C)
    (distinctAmounts : amountDue first ≠ amountDue second)
    (firstSettled : paid first = amountDue first)
    (secondSettled : paid second = amountDue second) :
    paid first ≠ paid second := fun h => distinctAmounts (firstSettled.symm.trans (h.trans secondSettled))

end Aquinas.TheTwoDirectionsAndMeasuresOfParticularJusticeDisputed
