import Scholasticism.Aquinas.GiftOfFortitude

namespace Aquinas.PreceptsOfFortitude

/-- II-II.140.1, co.. Aquinas distinguishes the end of adherence to God in divine law from the temporal ends of human laws. -/
theorem the_end_of_a_law_specifies_the_end_of_its_precepts_of_courage
    {L E : Type}
    (legislativeEnd endPrescribedForCourage : L → E)
    (divine civil : L)
    (lawgiver : ∀ l, endPrescribedForCourage l = legislativeEnd l)
    (ends : legislativeEnd divine ≠ legislativeEnd civil) :
    endPrescribedForCourage divine ≠ endPrescribedForCourage civil := fun h => ends ((lawgiver divine).symm.trans (h.trans (lawgiver civil)))

/-- II-II.140.2, co.. On Aquinas’s premise that instruction in divine law covers what right living requires, it must reach needed secondary virtues. -/
theorem completeness_of_instruction_extends_to_acts_of_allied_virtues
    {A : Type}
    (neededForRightLiving instructed alliedVirtueAct : A → Prop)
    (act : A)
    (secondary : alliedVirtueAct act)
    (need : neededForRightLiving act)
    (completeness : ∀ a, neededForRightLiving a → instructed a) :
    ∃ a, alliedVirtueAct a ∧ instructed a := ⟨act, secondary, completeness act need⟩

end Aquinas.PreceptsOfFortitude
