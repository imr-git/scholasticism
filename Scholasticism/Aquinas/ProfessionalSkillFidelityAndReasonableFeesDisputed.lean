import Scholasticism.Aquinas.AdvocacyAlmsgivingAndTheOfficesOfMercyDisputed

namespace Aquinas.ProfessionalSkillFidelityAndReasonableFeesDisputed

/-- II-II.71.3, arg. 1. The objector compares a physician’s success in a difficult illness to success in an unjust claim. The transfer requires any display of skill to merit moral praise. -/
theorem the_medical_analogy_in_the_objection_transfers_praise_for_skill_to_praise_for_the_use_made_of_it
    {A : Type}
    (showsSkill morallyPraiseworthy : A → Prop)
    (undertaking : A)
    (professionalSkill : showsSkill undertaking)
    (proposedTransfer : ∀ a, showsSkill a → morallyPraiseworthy a) :
    morallyPraiseworthy undertaking := proposedTransfer undertaking professionalSkill

/-- II-II.71.3, arg. 2. The objection equates stopping a wrongful act with betraying an undertaken cause. An account that permits withdrawal and forbids betrayal challenges the equation. -/
theorem the_ban_on_betraying_a_client_does_not_by_itself_settle_whether_an_advocate_can_withdraw
    {A : Type}
    (endsRepresentation betraysClient : A → Prop)
    (withdrawal : A)
    (ends : endsRepresentation withdrawal)
    (fidelity : ¬ betraysClient withdrawal) :
    ¬ (∀ a, endsRepresentation a → betraysClient a) := fun h => fidelity (h withdrawal ends)

/-- II-II.71.3, arg. 3. The objection proposes judging one defense by comparison with another and assumes a just end can make false evidence acceptable. The earlier rule against an unjust accusation blocks that assumption for its own kind of case. -/
theorem the_objection_about_means_and_ends_needs_moral_permission_for_its_comparison_case
    {A : Type}
    (claimsCommonAim falselyAccuses lawful : A → Prop)
    (claim : A)
    (publicPurpose : claimsCommonAim claim)
    (falsehood : falselyAccuses claim)
    (justice : ∀ a, lawful a → ¬ falselyAccuses a) :
    claimsCommonAim claim ∧ ¬ lawful claim := Aquinas.JusticeAndAccusation.seeking_a_common_good_does_not_justify_a_false_accusation claimsCommonAim falselyAccuses lawful claim publicPurpose falsehood justice

/-- II-II.71.3, s. c.. The contrary cites 2 Chronicles 19 on assistance to wrongdoing. Applying it to advocacy requires establishing the character of the claim and the assistance given. -/
theorem the_chronicles_reproof_is_applied_to_knowingly_helping_an_unjust_claim
    {A : Type}
    (knowinglySupportsInjustice aidsWrongdoing reproved : A → Prop)
    (representation : A)
    (character : knowinglySupportsInjustice representation)
    (assistance : ∀ a, knowinglySupportsInjustice a → aidsWrongdoing a)
    (chronicles : ∀ a, aidsWrongdoing a → reproved a) :
    reproved representation := chronicles representation (assistance representation character)

/-- II-II.71.3, ad 1. The reply distinguishes skill as an end of an art from justice in its employment. A wrong done to the opposite party defeats the inference from displayed skill to a just act. -/
theorem technical_excellence_in_an_undertaking_can_coexist_with_injustice_toward_a_third_party
    {A : Type}
    (expertPerformance wrongsThirdParty just : A → Prop)
    (caseInPoint : A)
    (art : expertPerformance caseInPoint)
    (injury : wrongsThirdParty caseInPoint)
    (justice : ∀ a, just a → ¬ wrongsThirdParty a) :
    expertPerformance caseInPoint ∧ ¬ just caseInPoint := ⟨art, fun h => justice caseInPoint h injury⟩

/-- II-II.71.3, ad 2. Aquinas distinguishes withdrawing or seeking an equitable settlement from betraying a confidence. A lawful withdrawal can cease support while retaining the duty of fidelity. -/
theorem termination_of_representation_can_preserve_fidelity_after_an_advocate_discovers_the_injustice_of_a_claim
    {A : Type}
    (endsSupport preservesConfidence breachesFidelity : A → Prop)
    (withdrawal : A)
    (stop : endsSupport withdrawal)
    (protection : preservesConfidence withdrawal)
    (faithful : ¬ breachesFidelity withdrawal) :
    ∃ a, endsSupport a ∧ preservesConfidence a ∧ ¬ breachesFidelity a := ⟨withdrawal, stop, protection, faithful⟩

/-- II-II.71.3, ad 3. The reply invokes Cicero and its earlier account of promises to opponents. That earlier theorem supplies the normative limit on the advocate’s conduct. -/
theorem the_obligation_of_fidelity_survives_opposition_between_the_parties_to_a_case
    {P : Type}
    (opponent promiseMade pledgeBinds : P → Prop)
    (other : P)
    (opposition : opponent other)
    (agreement : promiseMade other)
    (fidelity : ∀ p, promiseMade p → pledgeBinds p) :
    ∃ p, opponent p ∧ pledgeBinds p := Aquinas.CharityAndPublicPeace.a_promise_to_an_opponent_still_binds opponent promiseMade pledgeBinds other opposition agreement fidelity

/-- II-II.71.4, arg. 1. The objection draws on Luke 14 about inviting those who cannot repay. Its inference depends on treating every service an advocate may offer as the very act of mercy described. -/
theorem the_objection_from_luke_treats_every_occasion_for_advocacy_as_an_act_of_gratuitous_mercy
    {A : Type}
    (offeredAsMercy seeksHumanRepayment appropriateAim : A → Prop)
    (service : A)
    (charity : offeredAsMercy service)
    (paymentAsEnd : seeksHumanRepayment service)
    (luke : ∀ a, offeredAsMercy a → seeksHumanRepayment a → ¬ appropriateAim a) :
    ¬ appropriateAim service := luke service charity paymentAsEnd

/-- II-II.71.4, arg. 2. The objection treats payment to an advocate as sale of the spiritual good of legal knowledge, and invokes the rule against exchanging a spiritual good for a temporal one. -/
theorem the_spiritual_goods_objection_assumes_that_a_fee_for_labor_prices_the_knowledge_itself
    {A : Type}
    (pricesKnowledge monetaryExchange acceptable : A → Prop)
    (fee : A)
    (classification : pricesKnowledge fee)
    (payment : monetaryExchange fee)
    (spiritualRule : ∀ a, pricesKnowledge a → monetaryExchange a → ¬ acceptable a) :
    ¬ acceptable fee := spiritualRule fee classification payment

/-- II-II.71.4, arg. 3. The objection reasons from the prohibition on sale of a just verdict or true testimony to the prohibition on an advocate’s fee. This needs parity between offices. -/
theorem the_comparison_with_judges_and_witnesses_assumes_that_every_participant_holds_the_same_office
    {O : Type}
    (mayTakePrivateFee : O → Prop)
    (judge advocate : O)
    (judicialLimit : ¬ mayTakePrivateFee judge)
    (parity : mayTakePrivateFee advocate → mayTakePrivateFee judge) :
    ¬ mayTakePrivateFee advocate := fun h => judicialLimit (parity h)

/-- II-II.71.4, s. c.. The contrary cites Augustine on charging for legal counsel. The existence of one just compensated service refutes an unrestricted prohibition. -/
theorem augustines_letter_to_macedonius_supplies_a_case_of_lawful_payment_for_just_counsel
    {A : Type}
    (compensated just : A → Prop)
    (counsel : A)
    (payment : compensated counsel)
    (augustine : just counsel) :
    ¬ (∀ a, compensated a → ¬ just a) := fun h => h counsel payment augustine

/-- II-II.71.4, ad 1. The reply observes that almost anything saleable can be given to another in mercy. A legitimate sale defeats the rule identifying what can be donated with what must be donated. -/
theorem a_service_that_can_be_given_freely_need_not_be_owed_gratuitously_in_every_case
    {A : Type}
    (canGiveFreely owesGratuitously : A → Prop)
    (saleableGood : A)
    (giftPossible : canGiveFreely saleableGood)
    (salePermitted : ¬ owesGratuitously saleableGood) :
    ¬ (∀ a, canGiveFreely a → owesGratuitously a) := fun h => salePermitted (h saleableGood giftPossible)

/-- II-II.71.4, ad 2. Aquinas distinguishes the spiritual character of knowledge from the embodied work of applying it. The transaction can price labor without pricing knowledge itself. -/
theorem the_labor_of_applying_legal_knowledge_and_the_knowledge_itself_can_be_distinct_objects_of_payment
    {O : Type}
    (paidFor : O → Prop)
    (labor knowledge : O)
    (compensation : paidFor labor)
    (spiritual : ¬ paidFor knowledge) :
    labor ≠ knowledge := fun h => spiritual (h ▸ compensation)

/-- II-II.71.4, ad 3. Reimbursement depends on expense, not on the evidence supplied. -/
theorem reimbursement_of_the_same_expense_is_invariant_under_the_truth_value_of_a_witnesses_report :
    ∃ reimburse : Nat → Bool → Nat,
      (∀ cost, reimburse cost true = reimburse cost false) ∧
      reimburse 1 true ≠ reimburse 2 true :=
  ⟨fun cost _ => cost, fun _ => rfl, by decide⟩

end Aquinas.ProfessionalSkillFidelityAndReasonableFeesDisputed
