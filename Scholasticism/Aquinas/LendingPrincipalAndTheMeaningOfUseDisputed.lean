import Scholasticism.Aquinas.DisclosurePresentValueAndTheEndOfTradeDisputed
import Scholasticism.Aquinas.JusticeAndLoans

namespace Aquinas.LendingPrincipalAndTheMeaningOfUseDisputed

/-- II-II.78.1, arg. 1. The objection cites Luke 19 and the principle that following Christ’s example is good. The identification of the reported words with a literal exemplary transaction is a further premise. -/
theorem the_objection_from_lukes_parable_requires_taking_a_speakers_words_as_a_literal_model_for_the_loan
    {A : Type}
    (literallyExemplary permitted : A → Prop)
    (transaction : A)
    (reading : literallyExemplary transaction)
    (imitation : ∀ a, literallyExemplary a → permitted a) :
    permitted transaction := imitation transaction reading

/-- II-II.78.1, arg. 2. The objection reads Deuteronomy 23 as approval and the promise of lending to nations in Deuteronomy 28 as approval of a premium. Each interpretation is stronger than textual mention alone. -/
theorem the_two_passages_in_deuteronomy_support_the_objection_only_on_a_particular_reading_of_legal_permission
    {C : Type}
    (mentionedAsPermitted approved : C → Prop)
    (transaction : C)
    (text : mentionedAsPermitted transaction)
    (assumedSense : ∀ c, mentionedAsPermitted c → approved c) :
    approved transaction := assumedSense transaction text

/-- II-II.78.1, arg. 3. The objector infers moral permission from legal toleration of a practice. The argument is valid exactly with the added premise connecting the two senses. -/
theorem the_objection_from_civil_law_uses_civil_permission_as_a_sufficient_measure_of_justice
    {A : Type}
    (tolerated just : A → Prop)
    (practice : A)
    (civilRule : tolerated practice)
    (objectorsBridge : ∀ a, tolerated a → just a) :
    just practice := objectorsBridge practice civilRule

/-- II-II.78.1, arg. 4. The objection places both lending and expecting no return under the heading of counsel. Its conclusion depends on the second classification as well as the rule about counsel. -/
theorem the_objection_treats_the_two_clauses_in_luke_six_as_counsels_in_the_same_respect
    {A : Type}
    (mereCounsel omissionForbidden : A → Prop)
    (foregoingPremium : A)
    (classification : mereCounsel foregoingPremium)
    (counsel : ∀ a, mereCounsel a → ¬ omissionForbidden a) :
    ¬ omissionForbidden foregoingPremium := counsel foregoingPremium classification

/-- II-II.78.1, arg. 5. The objection moves from freedom to decline a loan to permission to charge for its use. A voluntary transfer with no separately compensable use refutes that general inference. -/
theorem no_general_duty_to_lend_does_not_by_itself_create_a_separately_priceable_good
    {C : Type}
    (freeToDecline separateUseClaim : C → Prop)
    (loan : C)
    (freedom : freeToDecline loan)
    (oneTransfer : ¬ separateUseClaim loan) :
    ¬ (∀ c, freeToDecline c → separateUseClaim c) := fun h => oneTransfer (h loan freedom)

/-- II-II.78.1, arg. 6. The objection points to the shared substance of silver. The uses of two silver objects may nevertheless differ. -/
theorem silver_in_common_does_not_settle_the_principal_use_of_the_coin_and_the_vessel
    {G M U : Type}
    (material : G → M)
    (principalUse : G → U)
    (coin vessel : G)
    (silver : M)
    (one : material coin = silver)
    (other : material vessel = silver)
    (useDifference : principalUse coin ≠ principalUse vessel) :
    material coin = material vessel ∧ principalUse coin ≠ principalUse vessel := ⟨one.trans other.symm, useDifference⟩

/-- II-II.78.1, arg. 7. The objector invokes a voluntary transfer of a person’s own goods. Its application assumes that acceptance of the terms amounts to voluntarily giving a gift without qualification. -/
theorem consenting_to_a_term_in_need_and_freely_giving_a_gift_are_different_descriptions
    {A : Type}
    (acceptedTerms freelyGivenGift lawfulReceipt : A → Prop)
    (payment : A)
    (assent : acceptedTerms payment)
    (proposedEquivalence : ∀ a, acceptedTerms a → freelyGivenGift a)
    (gift : ∀ a, freelyGivenGift a → lawfulReceipt a) :
    lawfulReceipt payment := gift payment (proposedEquivalence payment assent)

/-- II-II.78.1, s. c.. The contrary reads Exodus 22 as a prohibition on oppressing the poor borrower. The scope of the command includes the specified relation of lender and poor neighbor. -/
theorem the_exodus_text_addresses_a_lender_who_would_burden_a_poor_neighbor
    {C : Type}
    (burdensPoorBorrower forbiddenByExodus : C → Prop)
    (caseInText : C)
    (relation : burdensPoorBorrower caseInText)
    (precept : ∀ c, burdensPoorBorrower c → forbiddenByExodus c) :
    forbiddenByExodus caseInText := precept caseInText relation

/-- II-II.78.1, ad 1. Aquinas reads Luke 19 as a metaphor for growth in spiritual goods, wanted by God for the recipient’s good. The ends distinguish this reading from a literal financial charge. -/
theorem a_spiritual_increase_for_the_recipient_can_be_intended_without_an_increase_in_the_lenders_wealth
    {E : Type}
    (intendedForRecipient enrichesLender : E → Prop)
    (spiritualGrowth : E)
    (spiritualGood : intendedForRecipient spiritualGrowth)
    (divineNeedlessness : ¬ enrichesLender spiritualGrowth) :
    ¬ (∀ e, intendedForRecipient e → enrichesLender e) := fun h => divineNeedlessness (h spiritualGrowth spiritualGood)

/-- II-II.78.1, ad 2. The reply reads the promise as abundance sufficient to lend and distinguishes a historical concession from positive approval. Its interpretation of lending to other peoples does not concern every individual member of those peoples. -/
theorem the_promise_that_a_people_will_be_able_to_lend_does_not_entail_approval_of_a_charge_for_lending
    {C : Type}
    (canLend approvesPremium : C → Prop)
    (promisedProsperity : C)
    (deuteronomy : canLend promisedProsperity)
    (reading : ¬ approvesPremium promisedProsperity) :
    ¬ (∀ c, canLend c → approvesPremium c) := fun h => reading (h promisedProsperity deuteronomy)

/-- II-II.78.1, ad 3. Aquinas invokes the earlier principle that a human legislator may leave some wrong without civil prohibition. This is a distinction within his historical moral assessment. -/
theorem the_limits_of_civil_discipline_distinguish_toleration_of_a_loan_term_from_its_moral_approval
    {A : Type}
    (vice withinPublicCapacity prohibited : A → Prop)
    (practice : A)
    (moralAssessment : vice practice)
    (limit : ¬ withinPublicCapacity practice)
    (civilRule : ∀ a, prohibited a → withinPublicCapacity a) :
    ¬ (∀ a, vice a → prohibited a) := Aquinas.MoralForceOfLaw.civil_prohibition_need_not_cover_every_vice vice withinPublicCapacity prohibited practice moralAssessment limit civilRule

/-- II-II.78.1, ad 4. Aquinas distinguishes whether lending is required on a given occasion from what one may demand if one lends. He also records an alternative reading of hope as trust in God. -/
theorem a_counsel_to_undertake_a_loan_and_a_precept_governing_its_terms_can_have_distinct_fields_of_application
    {C : Type}
    (mustLend ifLendingMustAvoidPremium : C → Prop)
    (occasion : C)
    (noDemandToLend : ¬ mustLend occasion)
    (conditionalRule : ifLendingMustAvoidPremium occasion) :
    ¬ (∀ c, ifLendingMustAvoidPremium c → mustLend c) := fun h => noDemandToLend (h occasion conditionalRule)

/-- II-II.78.1, ad 5. Any positive premium exceeds a stipulated return of principal. -/
theorem any_positive_extra_charge_exceeds_the_single_equal_return_in_the_consumptive_loan_model
    (principal extra : Nat) (positive : 0 < extra) :
    principal < principal + extra ∧ principal + extra ≠ principal := by omega

/-- II-II.78.1, ad 6. The reply observes that a coin can be displayed or used as a pledge while still being the same physical coin. The distinction concerns the use specified by the transaction. -/
theorem an_individual_coin_can_have_a_nonconsumptive_use_distinct_from_its_spending_as_money
    {G U : Type}
    (consumes : G → U → Prop)
    (coin : G)
    (spending displayUse : U)
    (ordinary : consumes coin spending)
    (retained : ¬ consumes coin displayUse) :
    spending ≠ displayUse := fun h => retained (h ▸ ordinary)

/-- II-II.78.1, ad 7. Aquinas describes a payment accepted under need. His earlier analysis of mixed action supplies the distinction between choice in constrained circumstances and what would be chosen apart from them. -/
theorem the_earlier_analysis_of_conditional_choice_explains_why_an_agreement_under_need_does_not_establish_an_unconditional_gift
    {S A : Type}
    (chooses refuses : S → A → Prop)
    (necessity unconstrained : S)
    (contractTerm : A)
    (acceptance : chooses necessity contractTerm)
    (apartFromNeed : refuses unconstrained contractTerm)
    (opposition : ∀ s a, refuses s a → ¬ chooses s a) :
    chooses necessity contractTerm ∧ ¬ chooses unconstrained contractTerm ∧ necessity ≠ unconstrained := Aquinas.MoralVoluntary.fear_changes_the_circumstances_of_choice chooses refuses necessity unconstrained contractTerm acceptance apartFromNeed opposition

end Aquinas.LendingPrincipalAndTheMeaningOfUseDisputed
