import Scholasticism.Aquinas.TheTwoDirectionsAndMeasuresOfParticularJusticeDisputed

namespace Aquinas.CommonMatterAndCommensurationInExchangeDisputed

/-- II-II.61.3, arg. 1. The objection transfers the difference of matter between temperance and fortitude to the relation between two species of justice. -/
theorem a_common_genus_would_require_identical_matter_if_every_difference_of_matter_divided_the_genus_itself
    {V G M : Type}
    (genusOf : V → G)
    (materialField : V → M)
    (distribution exchange : V)
    (sharedGenus : genusOf distribution = genusOf exchange)
    (proposedTest : ∀ v w, genusOf v = genusOf w → materialField v = materialField w) :
    materialField distribution = materialField exchange := proposedTest distribution exchange sharedGenus

/-- II-II.61.3, arg. 2. The objection appeals to things entering both types of action. The earlier counterexample isolates its genuine overlap and the further question of the form of the action. -/
theorem a_good_such_as_money_can_be_both_distributed_and_exchanged_without_identifying_the_operations
    {A G R : Type}
    (goodIn : A → G)
    (relation : A → R)
    (distribution exchange : A)
    (sameGood : goodIn distribution = goodIn exchange)
    (differentRelation : relation distribution ≠ relation exchange) :
    ¬ (∀ x y, goodIn x = goodIn y → relation x = relation y) := Aquinas.JusticeAndProportion.the_same_external_good_can_be_distributed_or_exchanged goodIn relation distribution exchange sameGood differentRelation

/-- II-II.61.3, arg. 3. The objection adduces the variety of cases that Aristotle groups under commutative justice. This refutes a simple one-to-one mapping from material kind to species. -/
theorem transactions_of_different_material_kinds_can_fall_within_one_species_of_commutative_justice
    {A M V : Type}
    (matter : A → M)
    (species : A → V)
    (sale deposit : A)
    (typesDiffer : matter sale ≠ matter deposit)
    (commonSpecies : species sale = species deposit) :
    ¬ (∀ x y, species x = species y → matter x = matter y) := fun h => typesDiffer (h sale deposit commonSpecies)

/-- II-II.61.3, s. c.. The contrary points to distinct directive activities, individuating the two divisions by their objects of practical direction. -/
theorem the_ethics_assigns_distinct_operations_to_distributive_and_commutative_justice
    {A : Type}
    (allocatesCommonStock exchangesPrivateGoods : A → Prop)
    (allotment sale : A)
    (distribution : allocatesCommonStock allotment)
    (commutation : exchangesPrivateGoods sale ∧ ¬ allocatesCommonStock sale) :
    allotment ≠ sale ∧ exchangesPrivateGoods sale := ⟨fun h => commutation.2 (h ▸ distribution), commutation.1⟩

inductive TransferTitle where
  | freeGift | sale | deposit | loanForUse
  deriving DecidableEq

inductive TransferDebt where
  | none | price | returnAfterCustody | returnAfterUse
  deriving DecidableEq

def transferDebt : TransferTitle → TransferDebt
  | .freeGift => .none
  | .sale => .price
  | .deposit => .returnAfterCustody
  | .loanForUse => .returnAfterUse

/-- II-II.61.3, ad arg. The shared reply refers to the distinction just established in the body. -/
theorem the_same_material_good_can_be_given_sold_entrusted_or_lent_with_distinct_debts
    (title : TransferTitle) : transferDebt title = .none ↔ title = .freeGift := by
  cases title <;> simp [transferDebt]

/-- II-II.61.4, arg. 1. The objector takes the formula of divine judgment in Matthew 7 and applies it to justice without restriction. -/
theorem the_objection_reads_matthews_measure_for_measure_formula_as_the_form_of_every_kind_of_justice
    {A : Type}
    (just inScopeOfCitedFormula reciprocal : A → Prop)
    (unrestrictedScope : ∀ a, just a → inScopeOfCitedFormula a)
    (matthew : ∀ a, inScopeOfCitedFormula a → reciprocal a) :
    ∀ a, just a → reciprocal a := fun a h => matthew a (unrestrictedScope a h)

/-- II-II.61.4, arg. 2. The objection identifies the recipient’s standard of worth with a service previously rendered. It thereby reads the distribution through commutative recompense. -/
theorem treating_a_distributive_share_as_compensation_for_past_service_would_bring_it_under_reciprocity
    {A : Type}
    (distributes paysForService reciprocal : A → Prop)
    (allotment : A)
    (caseGiven : distributes allotment)
    (serviceReading : ∀ a, distributes a → paysForService a)
    (exchangeRule : ∀ a, paysForService a → reciprocal a) :
    reciprocal allotment := exchangeRule allotment (serviceReading allotment caseGiven)

/-- II-II.61.4, arg. 3. The objection assumes the external measure cannot include any difference originating in intention, and transfers equality of outward description to equality of judgment. -/
theorem excluding_voluntariness_from_every_assessment_of_the_matter_would_make_the_measure_indifferent_to_that_difference
    {A G D : Type}
    (outward : A → G)
    (measure : A → D)
    (intended unintended : A)
    (sameOutward : outward intended = outward unintended)
    (proposedCriterion : ∀ x y, outward x = outward y → measure x = measure y) :
    measure intended = measure unintended := proposedCriterion intended unintended sameOutward

/-- II-II.61.4, s. c.. The contrary invokes Aristotle’s argument against identifying every just act with reciprocity. The distinction of distributive shares supplies the counterinstance. -/
theorem aristotles_rejection_of_unqualified_reciprocity_has_a_counterinstance_in_a_just_share_not_repaying_a_prior_action
    {A : Type}
    (just recompensesPriorAct : A → Prop)
    (fairAllotment : A)
    (justice : just fairAllotment)
    (distributiveGround : ¬ recompensesPriorAct fairAllotment) :
    ¬ (∀ a, just a → recompensesPriorAct a) := fun h => distributiveGround (h fairAllotment justice)

/-- II-II.61.4, ad 1. The reply reads the passage as recompense of merit or fault. The formal result transfers a measure across the recompense relation without identifying every act of justice with it. -/
theorem matthews_measure_for_measure_applies_to_divine_recompense_as_one_determinate_relation
    {A M : Type}
    (measure : A → M)
    (recompense : A → A)
    (act : A)
    (scripturalRule : ∀ a, measure (recompense a) = measure a) :
    ∃ r, r = recompense act ∧ measure r = measure act := ⟨recompense act, rfl, scripturalRule act⟩

/-- II-II.61.4, ad 2. Aquinas distinguishes paying for service actually supplied from comparing the shares of different persons. The public identity of a payer is insufficient to distinguish the two. -/
theorem a_communitys_repayment_for_an_individuals_service_can_be_commutative_even_when_the_payer_is_the_whole
    {A : Type}
    (paidByCommunity repaysService compensatory : A → Prop)
    (payment : A)
    (facts : paidByCommunity payment ∧ repaysService payment)
    (criterion : ∀ a, repaysService a → compensatory a) :
    paidByCommunity payment ∧ compensatory payment := ⟨facts.1, criterion payment facts.2⟩

/-- II-II.61.4, ad 3. Aquinas says an intentionally inflicted injury can be greater as an injury. The model transmits a distinction in assessed gravity to a distinction in the measure under a single standard. -/
theorem taking_voluntariness_into_account_can_change_the_matter_assessed_while_preserving_a_common_standard_of_recompense
    {A G D : Type}
    (assessedGravity : A → G)
    (dueMeasure : G → D)
    (willed unwilled : A)
    (moralDifference : assessedGravity willed ≠ assessedGravity unwilled)
    (distinguishes : ∀ g h, dueMeasure g = dueMeasure h → g = h) :
    dueMeasure (assessedGravity willed) ≠ dueMeasure (assessedGravity unwilled) := fun h => moralDifference (distinguishes _ _ h)

end Aquinas.CommonMatterAndCommensurationInExchangeDisputed
