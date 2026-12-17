import Scholasticism.Aquinas.StudyAndDesireToKnow

namespace Aquinas.CuriosityAndKnowledge

/-- II-II.167.1, co.. Aquinas distinguishes truth as a good of the intellect from a disordered end for which knowledge is sought. -/
theorem knowing_a_truth_and_well_ordered_pursuit_of_it_can_diverge
    {A : Type}
    (acquiresTruth soughtForPride wellOrderedInquiry : A → Prop)
    (inquiry : A)
    (truth : acquiresTruth inquiry)
    (endOfAct : soughtForPride inquiry)
    (order : ∀ a, soughtForPride a → ¬ wellOrderedInquiry a) :
    ∃ a, acquiresTruth a ∧ ¬ wellOrderedInquiry a := ⟨inquiry, truth, order inquiry endOfAct⟩

/-- II-II.167.2, co.. Aquinas contrasts sensory inquiry serving understanding with scrutiny of a neighbor undertaken to disparage that neighbor. -/
theorem sensory_attention_can_serve_either_a_due_end_or_harmful_backbiting
    {A : Type}
    (seeksUnderstanding seeksToDisparage wellOrdered : A → Prop)
    (inquiry scrutiny : A)
    (understanding : seeksUnderstanding inquiry)
    (detraction : seeksToDisparage scrutiny)
    (legitimate : ∀ a, seeksUnderstanding a → wellOrdered a)
    (wrongful : ∀ a, seeksToDisparage a → ¬ wellOrdered a) :
    wellOrdered inquiry ∧ ¬ wellOrdered scrutiny := ⟨legitimate inquiry understanding, wrongful scrutiny detraction⟩

end Aquinas.CuriosityAndKnowledge
