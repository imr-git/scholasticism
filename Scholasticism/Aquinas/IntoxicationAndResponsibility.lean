import Scholasticism.Aquinas.SobrietyAndReason

namespace Aquinas.IntoxicationAndResponsibility

/-- II-II.150.1, co.. Aquinas distinguishes the impairment itself from the preceding act and allows a case of unsuspected potency without negligence. -/
theorem unforeseen_intoxication_can_diverge_from_a_culpable_choice
    {A : Type}
    (intoxicated knowinglyOrNegligentlyCaused culpableOnThisGround : A → Prop)
    (event : A)
    (effect : intoxicated event)
    (surprise : ¬ knowinglyOrNegligentlyCaused event)
    (attribution : ∀ a, culpableOnThisGround a → knowinglyOrNegligentlyCaused a) :
    ∃ a, intoxicated a ∧ ¬ culpableOnThisGround a := ⟨event, effect, fun h => surprise (attribution event h)⟩

/-- II-II.150.2, co.. The account of gravity depends on willingness to deprive oneself of reason’s exercise. -/
theorem choosing_known_impairment_has_a_different_moral_description_from_unforeseen_loss
    {A : Type}
    (knowinglyPrefersImpairment voluntarilyDisablesReason graveByChoice : A → Prop)
    (act : A)
    (choice : knowinglyPrefersImpairment act)
    (loss : ∀ a, knowinglyPrefersImpairment a → voluntarilyDisablesReason a)
    (gravity : ∀ a, voluntarilyDisablesReason a → graveByChoice a) :
    graveByChoice act := gravity act (loss act choice)

/-- II-II.150.3, co.. Aquinas ranks an offense immediately against divine good above one immediately against the human good of reason. -/
theorem the_good_deprived_supplies_the_principle_of_comparison
    {A : Type}
    (deprivesGreaterGood graverByObject : A → A → Prop)
    (divineOffense drunkenness : A)
    (goods : deprivesGreaterGood divineOffense drunkenness)
    (privation : ∀ a c, deprivesGreaterGood a c → graverByObject a c) :
    graverByObject divineOffense drunkenness := privation divineOffense drunkenness goods

/-- II-II.150.4, co.. Two impaired states can differ in the responsibility for the earlier choice through which the impairment arose. -/
theorem present_impairment_does_not_alone_settle_responsibility_for_its_consequences
    {A : Type}
    (presentlyImpaired antecedentlyCulpable : A → Prop)
    (unforeseen chosen : A)
    (states : presentlyImpaired unforeseen ∧ presentlyImpaired chosen)
    (causes : ¬ antecedentlyCulpable unforeseen ∧ antecedentlyCulpable chosen) :
    (∃ a, presentlyImpaired a ∧ ¬ antecedentlyCulpable a) ∧ (∃ a, presentlyImpaired a ∧ antecedentlyCulpable a) := ⟨⟨unforeseen, states.1, causes.1⟩, ⟨chosen, states.2, causes.2⟩⟩

end Aquinas.IntoxicationAndResponsibility
