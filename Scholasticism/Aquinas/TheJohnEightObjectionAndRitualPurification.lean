import Scholasticism.Lombard.RemissionAndPowerOfTheKeysArguments
import Scholasticism.Aquinas.ThePracticesOfDailyPenanceAndTheScopeOfRitualCleansing

namespace Aquinas.TheJohnEightObjectionAndRitualPurification

/-- III.87.4, arg. 1. On the quoted general premise, a still remaining fault cannot be among the lighter ones removed by the ceremonies. Aquinas’s reply restricts the actual ceremonial effect to a legal impurity; a moral fault outside that class cannot be declared pardoned from the cleansing. -/
theorem the_grave_fault_in_the_john_eight_objection_follows_only_on_a_premise_extending_the_ceremonies_to_every_lighter_fault
    {P F : Type}
    (accuser eligible : P → Prop)
    (remains cleared : P → F → Prop)
    (lighter grave : F → Prop)
    (person : P)
    (impurity fault : F)
    (legal : F → Prop)
    (riteClears : P → F → Prop)
    (remaining : ∀ p, accuser p → ∃ f, remains p f)
    (classes : ∀ f, lighter f ∨ grave f)
    (ceremonies : ∀ p f, accuser p → lighter f → cleared p f)
    (effect : ∀ p f, cleared p f → ¬ remains p f)
    (qualification : ∀ p, eligible p → ¬ (∃ f, grave f ∧ remains p f))
    (scene : ∀ p, eligible p → accuser p)
    (rite : riteClears person impurity)
    (classification : legal impurity ∧ ¬ legal fault)
    (rangeRule : ∀ x, riteClears person x → legal x) :
    (∀ p, accuser p → (∃ f, grave f ∧ remains p f)) ∧ (riteClears person impurity ∧ ¬ riteClears person fault) := ⟨(Lombard.the_accusers_remaining_fault_in_john_is_criminal_on_the_quoted_premise_that_the_ceremonies_have_removed_every_venial_one accuser eligible remains cleared lighter grave remaining classes ceremonies effect qualification scene).2.1,(Aquinas.ThePracticesOfDailyPenanceAndTheScopeOfRitualCleansing.the_legal_impurity_removed_by_the_ceremony_can_differ_from_the_moral_fault_whose_pardon_requires_grace person impurity fault legal riteClears rite classification rangeRule).1⟩

end Aquinas.TheJohnEightObjectionAndRitualPurification
