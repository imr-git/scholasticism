import Scholasticism.Lombard.FractionSacrificeAndMinisterArguments

namespace Aquinas.IntentionalUseAndPersistenceInTheTwoReadingsOfLombard

/-- III.80.3, ad 3. In his Scriptum Aquinas distinguishes two readings of Lombard’s cautious remark about the animal, which agree on absence of proper sacramental use. His Summa affirms persistence as long as the species remain. The two medieval works should therefore not be counted as making identical assertions. -/
theorem the_two_readings_of_the_masters_reservation_leave_nonintentional_contact_compatible_with_continuing_presence
    {R : Type}
    (properOnly departure : R)
    (takes properUse persists : R → Prop)
    (contact : takes properOnly ∧ takes departure)
    (incapacity : ¬ properUse properOnly ∧ ¬ properUse departure)
    (accounts : persists properOnly ∧ ¬ persists departure) :
    (takes properOnly ∧ ¬ properUse properOnly ∧ persists properOnly) ∧ (takes departure ∧ ¬ properUse departure ∧ ¬ persists departure) ∧ ¬ (∀ r, ¬ properUse r → ¬ persists r) := by
  have readings := Lombard.aquinas_allows_two_readings_of_lombards_denial_which_agree_on_sacramental_use_and_differ_on_presence properOnly departure takes properUse persists contact incapacity accounts
  exact ⟨readings.1,readings.2.1,readings.2.2.2⟩

end Aquinas.IntentionalUseAndPersistenceInTheTwoReadingsOfLombard
