import Scholasticism.Aquinas.PersonsWrongedAndPersonsResponsible

namespace Aquinas.TheAssemblyAtPassoverAndTheExampleOfTheShepherd

/-- I-II.73.10 arg. 1 and ad 1. Chronicles distinguishes the prayer at the Passover and its narrated reception. A report about that occasion leaves other deliberate violations open. -/
theorem hezekiahs_intercession_applies_to_the_assembly_without_settling_an_unrelated_deliberate_case
    {P : Type} (pilgrim official : P) (present seeks deficient forgiven : P → Prop)
    (atPassover : present pilgrim ∧ seeks pilgrim ∧ deficient pilgrim)
    (heard : ∀ p, present p → seeks p → deficient p → forgiven p)
    (other : ¬ present official ∧ seeks official ∧ ¬ forgiven official) :
    (present pilgrim ∧ seeks pilgrim ∧ forgiven pilgrim) ∧
    ¬ (∀ p, seeks p → forgiven p) := by
  have pardoned := PersonsWrongedAndPersonsResponsible.hezekiahs_prayer_gives_a_case_of_pardon_for_ritual_deficiency_among_those_seeking_god_in_their_heart
    pilgrim (fun p => present p ∧ seeks p) deficient forgiven
    ⟨⟨atPassover.1, atPassover.2.1⟩, atPassover.2.2⟩
    (fun p hp hd => heard p hp.1 hp.2 hd)
  exact ⟨⟨pardoned.1.1.1, pardoned.1.1.2, pardoned.1.2⟩,
    fun all => other.2.2 (all official other.2.1)⟩

/-- I-II.73.10 co. and ad 3. Wisdom 6 addresses rulers as recipients of an entrusted power. The same received good can underlie either faithful service or an ungrateful misuse. -/
theorem a_gift_common_to_two_stewards_leaves_ingratitude_dependent_on_the_use_each_makes_of_it
    {P : Type} (entrusted misuses ungrateful : P → Prop) (faithful unjust : P)
    (both : entrusted faithful ∧ entrusted unjust)
    (differentUses : ¬ misuses faithful ∧ misuses unjust)
    (criterion : ∀ p, entrusted p → (ungrateful p ↔ misuses p)) :
    ungrateful unjust ∧ ¬ ungrateful faithful ∧ ¬ (∀ p, entrusted p → ungrateful p) := by
  have one := (criterion unjust both.2).2 differentUses.2
  have other : ¬ ungrateful faithful := fun h => differentUses.1 ((criterion faithful both.1).1 h)
  exact ⟨one, other, fun all => other (all faithful both.1)⟩

/-- I-II.73.10 co. Gregory treats the imitation of an officeholder as an additional effect. Distinguish a case in which others follow from the fault an isolated person could incur. -/
theorem the_spread_of_an_officials_example_requires_a_follower_beyond_the_person_who_holds_the_office
    {P : Type} (leader follower isolated : P) (imitates : P → P → Prop)
    (follows : follower ≠ leader ∧ imitates follower leader)
    (alone : ∀ p, p ≠ isolated → ¬ imitates p isolated) :
    (∃ p, p ≠ leader ∧ imitates p leader) ∧
    ¬ (∃ p, p ≠ isolated ∧ imitates p isolated) ∧ leader ≠ isolated := by
  have spread : ∃ p, p ≠ leader ∧ imitates p leader := ⟨follower, follows⟩
  have single : ¬ (∃ p, p ≠ isolated ∧ imitates p isolated) := by
    rintro ⟨p, different, followed⟩
    exact alone p different followed
  exact ⟨spread, single, fun equality => single (equality ▸ spread)⟩

end Aquinas.TheAssemblyAtPassoverAndTheExampleOfTheShepherd
