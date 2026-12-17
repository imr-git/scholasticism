import Scholasticism.Aquinas.JusticeAndLoans

namespace Aquinas.JusticeInActAndOmission

/-- II-II.79.1, co.. Aquinas distinguishes giving the due that establishes an equality from avoiding further injury that would disrupt the equality now established. -/
theorem establishing_and_preserving_an_equality_are_complementary_offices
    {S : Type}
    (repaired preserved equal : S → Prop)
    (presentState nextState : S)
    (restoration : repaired presentState)
    (equality : ∀ s, repaired s → equal s)
    (dueCare : preserved nextState)
    (continuity : equal presentState → preserved nextState → equal nextState) :
    equal presentState ∧ equal nextState := ⟨equality presentState restoration, continuity (equality presentState restoration) dueCare⟩

/-- II-II.79.2, co.. The spatial analogy of crossing a boundary applies to an action prohibited by a negative precept. -/
theorem transgression_of_a_prohibition_requires_crossing_a_set_limit
    {A : Type}
    (crossedProhibitedLimit transgression : A → Prop)
    (act : A)
    (withinBounds : ¬ crossedProhibitedLimit act)
    (condition : ∀ a, transgression a → crossedProhibitedLimit a) :
    ¬ transgression act := fun h => withinBounds (condition act h)

/-- II-II.79.3, co.. Aquinas specifies omission by the duty attached to the good that went undone. -/
theorem failure_to_do_an_optional_good_is_not_an_omission_of_a_due_good
    {A : Type}
    (leftUndone due culpableOmission : A → Prop)
    (optionalAct : A)
    (notDone : leftUndone optionalAct)
    (optional : ¬ due optionalAct)
    (obligation : ∀ a, culpableOmission a → due a) :
    leftUndone optionalAct ∧ ¬ culpableOmission optionalAct := ⟨notDone, fun h => optional (obligation optionalAct h)⟩

/-- II-II.79.4, co.. Aquinas uses the stricter relation of contrariety to explain a comparison of transgression and omission under equal circumstances. -/
theorem contrariety_entails_absence_without_the_converse
    {A : Type}
    (contraryToVirtue lacksAct : A → Prop)
    (omission : A)
    (absent : lacksAct omission)
    (noContrary : ¬ contraryToVirtue omission)
    (contrary : ∀ a, contraryToVirtue a → lacksAct a) :
    (∀ a, contraryToVirtue a → lacksAct a) ∧ ¬ (∀ a, lacksAct a → contraryToVirtue a) := ⟨contrary, fun h => noContrary (h omission absent)⟩

end Aquinas.JusticeInActAndOmission
