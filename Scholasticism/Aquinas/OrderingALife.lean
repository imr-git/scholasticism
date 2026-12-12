import Scholasticism.Aquinas.SignsAndWitness

namespace Aquinas.OrderingALife

/-- II-II.179.1, co.. Aquinas names a human life after the activity principally sought, allowing that the same person engages in activities of the other kind. -/
theorem a_dominant_end_can_name_a_life_amid_other_activities
    {P A : Type}
    (chieflyPursues sometimesPursues : P → A → Prop)
    (receivesNameFrom : P → A → Prop)
    (person : P)
    (contemplation action : A)
    (dominant : chieflyPursues person contemplation)
    (mixedActs : sometimesPursues person action)
    (naming : ∀ p a, chieflyPursues p a → receivesNameFrom p a) :
    receivesNameFrom person contemplation ∧ sometimesPursues person action := ⟨naming person contemplation dominant, mixedActs⟩

/-- II-II.179.2, co.. Aquinas divides the end of intellectual activity into consideration of truth itself and outward action guided by that truth. -/
theorem classifying_the_end_of_intellect_suffices_to_classify_its_principal_life
    {P E : Type}
    (endOfLife : P → E)
    (truthAction outwardWork : E → Prop)
    (contemplative active : P → Prop)
    (ends : ∀ e, truthAction e ∨ outwardWork e)
    (contemplation : ∀ p, truthAction (endOfLife p) → contemplative p)
    (activity : ∀ p, outwardWork (endOfLife p) → active p) :
    ∀ p, contemplative p ∨ active p := fun p => (ends (endOfLife p)).elim (fun h => Or.inl (contemplation p h)) (fun h => Or.inr (activity p h))

end Aquinas.OrderingALife
