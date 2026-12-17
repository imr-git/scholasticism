import Scholasticism.Aquinas.HopePresumption

namespace Aquinas.HopePrecepts

/-- II-II.22.1, co.. Where reception of the divine law presupposes hope of a promised good, the hope excited by a promise can dispose its hearer to receive a precept. -/
theorem a_promise_can_introduce_hope_before_a_command_is_received
    {A : Type}
    (hearsPromise hopes disposedToObey : A → Prop)
    (hearer : A)
    (announcement : hearsPromise hearer)
    (promise : ∀ x, hearsPromise x → hopes x)
    (inducement : ∀ x, hopes x → disposedToObey x) :
    disposedToObey hearer := inducement hearer (promise hearer announcement)

/-- II-II.22.2, co.. A threat can induce observance while a command expressly calling for reverence directs an act whose object is God. -/
theorem reverence_and_fear_of_penalty_have_distinct_roles_in_a_law
    {L : Type}
    (inducesObservance directsReverence : L → Prop)
    (threat precept : L)
    (warning : inducesObservance threat)
    (command : directsReverence precept)
    (kinds : ¬ directsReverence threat) :
    threat ≠ precept ∧ inducesObservance threat := ⟨fun h => kinds (h.symm ▸ command), warning⟩

end Aquinas.HopePrecepts
