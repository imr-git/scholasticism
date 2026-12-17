import Scholasticism.Aquinas.CharityAndEnvy

namespace Aquinas.CharityAndDiscord

/-- II-II.37.1, co.. Two persons can seek the same good while reaching different judgments about how to achieve it. -/
theorem disagreement_in_opinion_can_leave_concord_of_wills_intact
    {P E M : Type}
    (wills : P → E)
    (judgesMeans : P → M)
    (first second : P)
    (commonEnd : wills first = wills second)
    (disagreement : judgesMeans first ≠ judgesMeans second) :
    ¬ (∀ x y, wills x = wills y → judgesMeans x = judgesMeans y) := fun h => disagreement (h first second commonEnd)

/-- II-II.37.2, co.. Refusal of a common end can arise when an agent insists upon the priority of what is their own, the connection Aquinas draws with vainglory. -/
theorem inordinate_private_preference_can_fracture_concord
    {A : Type}
    (privateFirst refusesCommon agrees : A → Prop)
    (person : A)
    (selfPreference : privateFirst person)
    (obstinacy : ∀ x, privateFirst x → refusesCommon x)
    (concord : ∀ x, agrees x → ¬ refusesCommon x) :
    ¬ agrees person := fun h => concord person h (obstinacy person selfPreference)

end Aquinas.CharityAndDiscord
