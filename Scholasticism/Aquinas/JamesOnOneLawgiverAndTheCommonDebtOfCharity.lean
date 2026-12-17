import Scholasticism.Aquinas.GoodsOrderedToEndsAndVirtuesOpposedToFaults

namespace Aquinas.JamesOnOneLawgiverAndTheCommonDebtOfCharity

/-- I-II.73.1, ad 1. James as interpreted by Aquinas supplies the identity of the giver. Lombard’s interpretation supplies opposition to charity and allows unequal gravity. The common duty and the particular deed are distinguished in both readings. -/
theorem one_transgression_can_answer_to_the_common_lawgiver_and_oppose_charity_without_instantiating_every_prohibited_action
    {A C L : Type}
    (lighter graver : A)
    (first second : C)
    (giver : C → L)
    (violates : A → C → Prop)
    (accountable : A → L → Prop)
    (againstCharity : A → Prop)
    (gravity : A → Nat)
    (one : violates lighter first)
    (another : ¬ violates lighter second)
    (grave : violates graver second)
    (root : ∀ a c, violates a c → againstCharity a)
    (degree : gravity lighter < gravity graver)
    (commonGiver : giver first = giver second)
    (liability : ∀ a c, violates a c → accountable a (giver c)) :
    (accountable lighter (giver second) ∧ againstCharity lighter ∧ ¬ (∀ c, violates lighter c)) ∧ ¬ (∀ x y, againstCharity x → againstCharity y → gravity x = gravity y) := by
  have james := Aquinas.CommonLiabilityAndUnequalDisorders.transgressing_one_of_two_commands_from_one_lawgiver_can_incur_liability_to_him_without_committing_the_other_transgression lighter first second giver violates accountable commonGiver ⟨one,another⟩ liability
  have master := Lombard.the_distinction_between_the_root_of_all_the_commandments_and_each_separate_deed_preserves_the_scope_of_jamess_conclusion lighter graver first second violates againstCharity gravity one another grave root degree
  exact ⟨⟨james.1.1,master.1.1,master.1.2.2⟩,master.2.1⟩

end Aquinas.JamesOnOneLawgiverAndTheCommonDebtOfCharity
