import Scholasticism.Aquinas.FaithImpenitence

namespace Aquinas.FaithIntellectualFaults

/-- II-II.15.1, co.. An impediment to actual thinking can occur in a person who retains the rational principle, a distinction needed before attributing fault. -/
theorem failure_to_exercise_intellect_does_not_imply_loss_of_reason
    {A : Type}
    (rational currentlySees impeded : A → Prop)
    (person : A)
    (nature : rational person)
    (impediment : impeded person)
    (obstruction : ∀ x, impeded x → ¬ currentlySees x) :
    ¬ (∀ x, ¬ currentlySees x → ¬ rational x) := fun h => h person (obstruction person impediment) nature

/-- II-II.15.2, co.. Someone who eventually apprehends an intelligible object with difficulty supplies a distinction between dullness and complete blindness in its regard. -/
theorem a_difficult_apprehension_differs_from_total_blindness
    {A T : Type}
    (difficult apprehends blindTo : A → T → Prop)
    (person : A)
    (object : T)
    (dull : difficult person object)
    (ultimateGrasp : apprehends person object)
    (blindness : ∀ a t, blindTo a t → ¬ apprehends a t) :
    difficult person object ∧ ¬ blindTo person object := ⟨dull, fun h => blindness person object h ultimateGrasp⟩

/-- II-II.15.3, co.. The explanation appeals to attention absorbed by sensibles and the freedom from competing images needed for a particular intellectual act. -/
theorem preoccupation_can_impede_intellectual_abstraction
    {A : Type}
    (absorbed freeToAbstract studiesIntelligible : A → Prop)
    (episode : A)
    (engrossed : absorbed episode)
    (capture : ∀ a, absorbed a → ¬ freeToAbstract a)
    (abstraction : ∀ a, studiesIntelligible a → freeToAbstract a) :
    ¬ studiesIntelligible episode := fun h => capture episode engrossed (abstraction episode h)

end Aquinas.FaithIntellectualFaults
