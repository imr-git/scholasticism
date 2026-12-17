import Scholasticism.Aquinas.FlatteryAndPleasure

namespace Aquinas.ContentionAndCompany

/-- II-II.116.1, co.. Aquinas distinguishes an aim to grieve one’s interlocutor from mere disagreement over a proposition. -/
theorem contradicting_to_distress_the_speaker_defeats_affable_conversation
    {A : Type}
    (aimsToDistress needlessGrief affable : A → Prop)
    (contradiction : A)
    (motive : aimsToDistress contradiction)
    (endOfDispute : ∀ a, aimsToDistress a → needlessGrief a)
    (sociability : ∀ a, affable a → ¬ needlessGrief a) :
    ¬ affable contradiction := fun h => sociability contradiction h (endOfDispute contradiction motive)

/-- II-II.116.2, co.. Contentiousness opposes the principal end of affability, while a deceptive gain can aggravate a particular flattery. -/
theorem the_species_and_the_added_motive_can_give_different_rankings_of_social_faults
    {A : Type}
    (graverByKind graverInCase : A → A → Prop)
    (contention flattery : A)
    (kind : graverByKind contention flattery)
    (motive : graverInCase flattery contention)
    (asymmetry : ∀ a c, graverInCase a c → ¬ graverInCase c a) :
    ¬ (∀ a c, graverByKind a c → graverInCase a c) := fun h => asymmetry flattery contention motive (h contention flattery kind)

end Aquinas.ContentionAndCompany
