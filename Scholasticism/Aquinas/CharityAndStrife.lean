import Scholasticism.Aquinas.CharityAndPublicPeace

namespace Aquinas.CharityAndStrife

/-- II-II.41.1, co.. Aquinas distinguishes the person who initiates a quarrel from the person who seeks to avoid injury, requiring a further examination of will. -/
theorem a_common_outward_description_does_not_identify_each_partys_intention
    {P : Type}
    (involved intendsUnjustInjury : P → Prop)
    (person : P)
    (eventParticipation : involved person)
    (intent : ¬ intendsUnjustInjury person) :
    ¬ (∀ p, involved p → intendsUnjustInjury p) := fun h => intent (h person eventParticipation)

/-- II-II.41.2, co.. Aquinas identifies anger’s desire for retaliation as the motive that can carry opposition into a quarrel. -/
theorem a_desire_for_retaliation_can_explain_quarreling
    {A : Type}
    (angry seeksRetaliation proneToStrife : A → Prop)
    (agent : A)
    (passion : angry agent)
    (motive : ∀ p, angry p → seeksRetaliation p)
    (tendency : ∀ p, seeksRetaliation p → proneToStrife p) :
    proneToStrife agent := tendency agent (motive agent passion)

end Aquinas.CharityAndStrife
