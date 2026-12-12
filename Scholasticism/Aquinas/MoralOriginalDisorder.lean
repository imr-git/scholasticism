import Scholasticism.Aquinas.MoralOriginalTransmission

namespace Aquinas.MoralOriginalDisorder

/-- I-II.82.1. A settled disorder resulting from the dissolution of harmony counts as habit in the sense applied to health and illness. -/
theorem lost_harmony_constitutes_a_disposition_in_the_broad_sense
    {D : Type}
    (settledDisorder stableDisposition broadHabit : D → Prop)
    (d : D)
    (loss : settledDisorder d)
    (condition : ∀ x, settledDisorder x → stableDisposition x)
    (senseOfHabit : ∀ x, stableDisposition x → broadHabit x) :
    broadHabit d := senseOfHabit d (condition d loss)

/-- One formal privation, individuated by its bearer. -/
structure Instance (Person : Type) where
  bearer : Person

/-- I-II.82.2. One formal type need not be numerically one across persons. -/
theorem common_type_distinct_instances {Person : Type} (a b : Person) (distinct : a ≠ b) :
    (Instance.mk a : Instance Person) ≠ Instance.mk b := by
  intro eq
  exact distinct (congrArg Instance.bearer eq)

/-- I-II.82.3. Loss of proper subjection disorders the powers, whose turning toward changeable goods supplies the material aspect. -/
theorem formal_privation_and_material_concupiscence_differ_in_role
    {A : Type}
    (lacksJustice powersDisordered seeksChangeable formalDefect materialConcupiscence : A → Prop)
    (a : A)
    (privation : lacksJustice a)
    (governance : ∀ x, lacksJustice x → powersDisordered x)
    (movement : ∀ x, powersDisordered x → seeksChangeable x)
    (form : ∀ x, lacksJustice x → formalDefect x)
    (matter : ∀ x, seeksChangeable x → materialConcupiscence x) :
    formalDefect a ∧ materialConcupiscence a := ⟨form a privation, matter a (movement a (governance a privation))⟩

/-- I-II.82.4. Total privation of the one gift leaves the same remainder for both bearers. -/
theorem a_whole_privation_gives_no_unequal_remainders
    {A G : Type}
    (remaining : A → G)
    (noneLeft : G)
    (whollyDeprived : A → Prop)
    (a b : A)
    (first : whollyDeprived a)
    (second : whollyDeprived b)
    (totality : ∀ x, whollyDeprived x → remaining x = noneLeft) :
    remaining a = remaining b := (totality a first).trans (totality b second).symm

end Aquinas.MoralOriginalDisorder
