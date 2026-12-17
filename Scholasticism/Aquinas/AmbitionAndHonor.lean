import Scholasticism.Aquinas.PresumptionAndCapacity

namespace Aquinas.AmbitionAndHonor

/-- II-II.131.1, co.. Aquinas distinguishes the fact of excellence, its divine source, and the further benefit for which honor should be received. -/
theorem a_deserved_honor_can_still_be_desired_under_an_improper_end
    {A : Type}
    (fittingDesert seeksAsFinalEnd dulyOrdered : A → Prop)
    (honor : A)
    (desert : fittingDesert honor)
    (intention : seeksAsFinalEnd honor)
    (order : ∀ a, dulyOrdered a → ¬ seeksAsFinalEnd a) :
    ∃ a, fittingDesert a ∧ ¬ dulyOrdered a := ⟨honor, desert, fun h => order honor h intention⟩

/-- II-II.131.2, co.. Ambition is opposed to magnanimity because the two relate differently to the same object of honor. -/
theorem an_inordinate_desire_for_honor_excludes_magnanimitys_due_use
    {A : Type}
    (ambitious measuredInHonor magnanimous : A → Prop)
    (desire : A)
    (appetite : ambitious desire)
    (disorder : ∀ a, ambitious a → ¬ measuredInHonor a)
    (virtue : ∀ a, magnanimous a → measuredInHonor a) :
    ¬ magnanimous desire := fun h => disorder desire appetite (virtue desire h)

end Aquinas.AmbitionAndHonor
