import Scholasticism.Aquinas.CharityAndStrife

namespace Aquinas.CharityAndCivicUnity

/-- II-II.42.1, co.. A private disagreement and the fracture of a community need not be the same kind of disorder because the goods to which they are opposed differ. -/
theorem civil_peace_is_a_distinct_good_whose_rupture_has_a_distinct_object
    {F G : Type}
    (opposedGood : F → G)
    (privateQuarrel civilRupture : F)
    (privateAccord civicUnity : G)
    (privateObject : opposedGood privateQuarrel = privateAccord)
    (publicObject : opposedGood civilRupture = civicUnity)
    (distinct : privateAccord ≠ civicUnity) :
    privateQuarrel ≠ civilRupture := fun h => distinct (privateObject.symm.trans ((congrArg opposedGood h).trans publicObject))

/-- II-II.42.2, co.. Someone seeking to preserve the common good in a dispute need not intend the rupture that Aquinas describes as sedition. -/
theorem disagreement_alone_does_not_establish_opposition_to_the_common_good
    {A : Type}
    (disputes intendsRupture seditious : A → Prop)
    (act : A)
    (disagreement : disputes act)
    (commonGood : ¬ intendsRupture act)
    (objectRule : ∀ a, seditious a → intendsRupture a) :
    disputes act ∧ ¬ seditious act := ⟨disagreement, fun h => commonGood (objectRule act h)⟩

end Aquinas.CharityAndCivicUnity
