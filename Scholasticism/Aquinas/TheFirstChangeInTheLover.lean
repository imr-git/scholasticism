import Scholasticism.Aquinas.MoralLove

namespace Aquinas.TheFirstChangeInTheLover

/-- I-II.26.2 arg. 1 and ad 1. Dionysius calls love a power in view
of the further movement it produces. A received affection can be a
principle of action without being an acquired or infused habit of virtue. -/
theorem a_received_affection_can_initiate_action_without_being_a_settled_virtue
    {Episode : Type} (p : Episode) (received prompts power passion virtue habit : Episode → Prop)
    (affected : received p) (moves : prompts p) (principle : ∀ x, prompts x → power x)
    (undergoes : ∀ x, received x → passion x) (settled : ∀ x, virtue x → habit x)
    (transient : ¬ habit p) :
    (power p ∧ passion p) ∧ ¬ virtue p ∧ ¬ (∀ x, power x → virtue x) := by
  have active := principle p moves
  have noVirtue := fun h => transient (settled p h)
  exact ⟨⟨active, undergoes p affected⟩, noVirtue, fun all => noVirtue (all p active)⟩

/-- I-II.26.2 arg. 3, co., ad 3. Desire presupposes that the appetite
has already been fitted to its object. The same fitting can be present
in another episode in which the agent is not seeking an absent object. -/
theorem being_changed_by_the_good_and_moving_toward_it_are_distinguishable
    {Lover Good : Type} (lover : Lover) (absent present : Good)
    (pleases seeks changed passion : Lover → Good → Prop)
    (movement : seeks lover absent) (liking : ∀ p x, seeks p x → pleases p x)
    (attraction : ∀ p x, pleases p x → changed p x)
    (passivity : ∀ p x, changed p x → passion p x)
    (delight : pleases lover present) (attained : ¬ seeks lover present) :
    (pleases lover absent ∧ passion lover absent) ∧ passion lover present ∧
    ¬ (∀ x, passion lover x → seeks lover x) := by
  have prior := Aquinas.MoralLove.love_as_first_affection pleases seeks changed passion
    lover absent movement liking attraction passivity
  have rest := passivity lover present (attraction lover present delight)
  exact ⟨prior, rest, fun all => attained (all present rest)⟩

/-- I-II.26.2 co. The desired thing is initially present in intention.
The very same object can later be attained in reality. Identity of the
object does not identify intention and possession in the first moment. -/
theorem one_good_can_be_first_in_intention_and_last_in_real_possession
    {Good : Type} (good : Good) (intended possessed : Good → Bool → Prop)
    (attracts : intended good false) (absent : ¬ possessed good false)
    (attained : possessed good true) :
    (∃ x, intended x false ∧ ¬ possessed x false ∧ possessed x true) ∧
    ¬ (∀ x t, intended x t → possessed x t) :=
  ⟨⟨good, attracts, absent, attained⟩, fun all => absent (all good false attracts)⟩

/-- I-II.26.2 arg. 2 and ad 2. An affection can regard the friend as
another self and cause an affective bond between distinct persons. The
resulting relation and the alteration of appetite have different subjects. -/
theorem the_unity_love_effects_need_not_erase_the_distinction_between_lover_and_beloved
    {Person : Type} (lover friend : Person) (pleases asSelf joined : Person → Person → Prop)
    (distinct : lover ≠ friend) (affection : pleases lover friend)
    (fitting : ∀ x y, pleases x y → asSelf x y) (bond : ∀ x y, asSelf x y → joined x y) :
    (asSelf lover friend ∧ joined lover friend) ∧ ¬ (∀ x y, joined x y → x = y) := by
  have kin := fitting lover friend affection
  have union := bond lover friend kin
  exact ⟨⟨kin, union⟩, fun all => distinct (all lover friend union)⟩

/-- I-II.26.2 ad 2. The affection's onset can effect a bond that continues.
The moments at which the agent is first affected and those at which the
relation holds therefore need not have the same extension. -/
theorem the_bond_can_persist_beyond_the_first_alteration_of_appetite :
    ∃ onset bond : Bool → Prop,
      onset false ∧ bond false ∧ ¬ onset true ∧ bond true ∧
      ¬ (∀ t, onset t ↔ bond t) := by
  exact ⟨fun t => t = false, fun _ => True, rfl, trivial, by decide, trivial,
    fun all => Bool.noConfusion ((all true).mpr trivial)⟩

end Aquinas.TheFirstChangeInTheLover
