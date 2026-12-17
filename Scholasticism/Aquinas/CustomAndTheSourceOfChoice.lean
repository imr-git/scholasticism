import Scholasticism.Aquinas.MoralVirtueDivision
import Scholasticism.Aquinas.MoralChoice

namespace Aquinas.CustomAndTheSourceOfChoice

/-- Practice can become a disposition resembling nature. An intellectual
habit can also have its acts repeated without becoming a moral virtue. -/
theorem the_frequency_of_a_practised_act_cannot_identify_the_subject_of_its_habit
    {H : Type} (moral inclines appetite speculative practiced : H → Prop) (science character : H)
    (meaning : ∀ h, moral h → inclines h) (motive : ∀ h, inclines h → appetite h)
    (knowledge : speculative science) (distinct : ∀ h, speculative h → ¬ appetite h)
    (repeats : practiced science ∧ practiced character) (virtue : moral character) :
    (practiced science ∧ ¬ moral science) ∧ (practiced character ∧ appetite character) ∧
    ¬ (∀ h, practiced h → moral h) := by
  have counter := MoralVirtueDivision.inclination_sets_moral_virtue_apart moral inclines appetite speculative
    science meaning motive knowledge distinct
  exact ⟨⟨repeats.1,counter⟩,⟨repeats.2,motive character (meaning character virtue)⟩,fun h => counter (h science repeats.1)⟩

/-- In Acts the saving requirement is someone's reported assertion. A text
can attest the use of a word in that assertion without affirming the assertion. -/
theorem a_report_can_attest_the_language_of_a_custom_without_endorsing_the_claim_reported :
    let recorded := fun (_utterance : Bool) => True
    let affirmed := fun (utterance : Bool) => utterance = true
    (recorded false ∧ ¬ affirmed false) ∧ recorded true ∧ affirmed true ∧
    ¬ (∀ u, recorded u → affirmed u) := by
  exact ⟨⟨trivial,by decide⟩,trivial,rfl,fun h => (by decide : false ≠ true) (h false trivial)⟩

/-- Acts of a science may be chosen. The choice has an appetitive subject
and a rational form, while the science need not be what elicits the choice. -/
theorem choosing_to_exercise_a_science_does_not_make_the_science_the_principle_of_choice
    {A H : Type} (chosen moves ordered appetitive informed : A → Prop) (act : A)
    (elements : ∀ a, chosen a → moves a ∧ ordered a) (subject : ∀ a, moves a → appetitive a)
    (form : ∀ a, ordered a → informed a) (election : chosen act)
    (exercise source : H → A → Prop) (science moralHabit : H)
    (learned : exercise science act) (choiceFrom : source moralHabit act) (limit : ¬ source science act) :
    (appetitive act ∧ informed act) ∧ science ≠ moralHabit ∧
    ¬ (∀ h a, chosen a → exercise h a → source h a) := by
  have parts := MoralChoice.choice_is_appetite_informed_by_reason chosen moves ordered appetitive informed
    act elements subject form election
  exact ⟨parts,fun eq => limit (eq ▸ choiceFrom),fun all => limit (all science act election learned)⟩

/-- Both an intellectual performance and a virtuous choice can agree with
reason. Nature's likeness in the third reply concerns the origin of movement. -/
theorem agreeing_with_reason_does_not_ensure_that_a_habit_moves_the_agent_to_act
    {H : Type} (agrees moves moral : H → Prop) (science character : H)
    (shared : agrees science ∧ agrees character) (still : ¬ moves science)
    (inclination : ∀ h, moral h → moves h) (virtue : moral character) :
    (agrees science ∧ ¬ moral science) ∧ (agrees character ∧ moves character) ∧
    ¬ (∀ h, agrees h → moral h) := by
  have other := fun h => still (inclination science h)
  exact ⟨⟨shared.1,other⟩,⟨shared.2,inclination character virtue⟩,fun all => other (all science shared.1)⟩

/-- Natural inclination can be predicated of an animal without ascribing
the rational choice required for a human moral virtue. -/
theorem an_animals_characteristic_inclination_does_not_yet_establish_rational_election
    {S : Type} (inclined chooses moral : S → Prop) (lion person : S)
    (shared : inclined lion ∧ inclined person) (animal : ¬ chooses lion)
    (requirement : ∀ s, moral s → chooses s) (virtue : moral person) :
    (inclined lion ∧ ¬ moral lion) ∧ chooses person ∧
    ¬ (∀ s, inclined s → moral s) := by
  have lacks := fun h => animal (requirement lion h)
  exact ⟨⟨shared.1,lacks⟩,requirement person virtue,fun all => lacks (all lion shared.1)⟩

end Aquinas.CustomAndTheSourceOfChoice
