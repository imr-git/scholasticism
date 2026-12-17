import Scholasticism.Aquinas.AngerAndItsMeasure

namespace Aquinas.CrueltyAndClemency

/-- II-II.159.1, co.. The contrast is drawn with the measure of an outward penalty, the distinctive object of clemency. -/
theorem undue_severity_conflicts_with_the_moderation_of_clemency
    {A : Type}
    (undueSeverity proportionate clement : A → Prop)
    (sanction : A)
    (excess : undueSeverity sanction)
    (measure : ∀ a, undueSeverity a → ¬ proportionate a)
    (virtue : ∀ a, clement a → proportionate a) :
    ¬ clement sanction := fun h => measure sanction excess (virtue sanction h)

/-- II-II.159.2, co.. Aquinas distinguishes cruelty, which considers a fault but exceeds measure, from ferocity, which disregards fault. -/
theorem excessive_response_to_fault_and_delight_in_suffering_differ_in_their_object
    {A : Type}
    (considersFault excessiveResponse ignoresFault : A → Prop)
    (cruelty ferocity : A)
    (firstCase : considersFault cruelty ∧ excessiveResponse cruelty)
    (secondCase : ignoresFault ferocity)
    (exclusion : ∀ a, ignoresFault a → ¬ considersFault a) :
    cruelty ≠ ferocity := fun h => exclusion ferocity secondCase (h ▸ firstCase.1)

end Aquinas.CrueltyAndClemency
