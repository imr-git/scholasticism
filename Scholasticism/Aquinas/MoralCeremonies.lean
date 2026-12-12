import Scholasticism.Aquinas.MoralDecalogue

namespace Aquinas.MoralCeremonies

/-- I-II.101.1. The moral duty to give God worship can be determined in an outward rite and thereby obtain a ceremonial specification. -/
theorem worship_determines_the_reference_of_ceremonial_law
    {P : Type}
    (specifiesWorship outwardObservance ceremonial : P → Prop)
    (p : P)
    (dutyDetermined : specifiesWorship p)
    (practice : ∀ x, specifiesWorship x → outwardObservance x)
    (kind : ∀ x, specifiesWorship x → outwardObservance x → ceremonial x) :
    ceremonial p := Aquinas.MoralOldPrecepts.ceremonial_precept_determines_worship specifiesWorship outwardObservance ceremonial p dutyDetermined practice kind

/-- I-II.101.2. A sign commemorating a past event has a different temporal reference from a sign anticipating that event. -/
theorem the_figure_changes_as_the_signified_event_is_fulfilled
    {R T : Type}
    (refersTo : R → T)
    (prediction commemoration : R)
    (future past : T)
    (earlier : refersTo prediction = future)
    (later : refersTo commemoration = past)
    (timeOrder : future ≠ past) :
    prediction ≠ commemoration := fun h => timeOrder (earlier.symm.trans ((congrArg refersTo h).trans later))

/-- I-II.101.3. Different benefits of one mystery can be represented by different rites, without multiplying the ultimate object of worship. -/
theorem one_mystery_can_call_for_multiple_figures
    {R B : Type}
    (depictedBenefit : R → B)
    (riteA riteB : R)
    (distinctBenefits : depictedBenefit riteA ≠ depictedBenefit riteB) :
    riteA ≠ riteB := fun h => distinctBenefits (congrArg depictedBenefit h)

/-- I-II.101.4. Sacrifices, sacred instruments, consecratory rites and observances answer to worship itself, its instruments, the institution of worshippers and their conduct. -/
theorem four_ceremonial_classes_follow_the_parts_of_worship
    {R : Type}
    (offering instrument initiation conduct : R → Prop)
    (classified : R → Prop)
    (r : R)
    (roles : offering r ∨ instrument r ∨ initiation r ∨ conduct r)
    (sacrifice : ∀ x, offering x → classified x)
    (sacred : ∀ x, instrument x → classified x)
    (sacrament : ∀ x, initiation x → classified x)
    (observance : ∀ x, conduct x → classified x) :
    classified r := roles.elim (sacrifice r) (fun h => h.elim (sacred r) (fun k => k.elim (sacrament r) (observance r)))

end Aquinas.MoralCeremonies
