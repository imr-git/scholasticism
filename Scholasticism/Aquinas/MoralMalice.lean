import Scholasticism.Aquinas.MoralWeakness

namespace Aquinas.MoralMalice

/-- I-II.78.1. Preferring a temporal good enough to accept a known deprivation makes the deprivation indirectly chosen. -/
theorem a_known_spiritual_loss_can_be_chosen_for_a_temporal_gain
    {A : Type}
    (acceptsLoss knowsLoss choosesLoss deliberateMalice : A → Prop)
    (a : A)
    (preference : acceptsLoss a)
    (awareness : knowsLoss a)
    (election : ∀ x, acceptsLoss x → knowsLoss x → choosesLoss x)
    (malice : ∀ x, choosesLoss x → deliberateMalice x) :
    deliberateMalice a := malice a (election a preference awareness)

/-- I-II.78.2. A vicious habit makes its own object attractive and choosing it despite spiritual loss constitutes deliberate malice. -/
theorem acting_from_a_vicious_habit_is_a_choice_of_its_congenial_good
    {A : Type}
    (usesViciousHabit congenialChoice acceptsLoss malicious : A → Prop)
    (a : A)
    (exercise : usesViciousHabit a)
    (formedTaste : ∀ x, usesViciousHabit x → congenialChoice x)
    (disorder : ∀ x, congenialChoice x → acceptsLoss x)
    (criterion : ∀ x, acceptsLoss x → malicious x) :
    malicious a := criterion a (disorder a (formedTaste a exercise))

/-- I-II.78.3. Loss of hope or fear can release deliberate wrongdoing in an agent who lacks a prior habit of that wrong. -/
theorem a_removed_restraint_can_allow_malice_without_a_settled_vice
    {A : Type}
    (restraintRemoved deliberateWrong viciousHabit malicious : A → Prop)
    (a : A)
    (caseFacts : restraintRemoved a ∧ deliberateWrong a ∧ ¬ viciousHabit a)
    (unbridled : ∀ x, restraintRemoved x → deliberateWrong x → malicious x) :
    ¬ (∀ x, malicious x → viciousHabit x) := fun h => caseFacts.2.2 (h a (unbridled a caseFacts.1 caseFacts.2.1))

/-- I-II.78.4. Malice disorders the practical principle itself while passion can interrupt a purpose that still aims at good. -/
theorem a_defect_at_the_end_is_graver_than_temporary_interruption
    {A : Type}
    (corruptEnd temporarilyImpeded : A → Prop)
    (graver : A → A → Prop)
    (malice passion : A)
    (principle : corruptEnd malice)
    (interruption : temporarilyImpeded passion)
    (danger : ∀ x y, corruptEnd x → temporarilyImpeded y → graver x y) :
    graver malice passion := danger malice passion principle interruption

end Aquinas.MoralMalice
