import Scholasticism.Aquinas.MoralNeedForGrace

namespace Aquinas.MoralEssenceOfGrace

/-- I-II.110.1. In Aquinas’s account God’s special love causes the supernatural good willed to the person. -/
theorem divine_love_produces_a_good_in_the_recipient
    {A : Type}
    (speciallyLoved willsEternalGood receivesSupernaturalGood : A → Prop)
    (a : A)
    (gift : speciallyLoved a)
    (will : ∀ x, speciallyLoved x → willsEternalGood x)
    (causality : ∀ x, willsEternalGood x → receivesSupernaturalGood x) :
    receivesSupernaturalGood a := causality a (will a gift)

/-- I-II.110.2. Aquinas extends the provision of intrinsic forms for natural action to the gift ordering a creature to supernatural life. -/
theorem an_abiding_principle_disposes_its_subject_for_supernatural_action
    {A : Type}
    (orderedToGlory stablePrinciple supernaturalQuality : A → Prop)
    (a : A)
    (destination : orderedToGlory a)
    (providence : ∀ x, orderedToGlory x → stablePrinciple x)
    (form : ∀ x, stablePrinciple x → orderedToGlory x → supernaturalQuality x) :
    supernaturalQuality a := form a (providence a destination) destination

/-- I-II.110.3. The intrinsic principle of supernatural life and an operative virtue derived from it bear an asymmetric relation of origin. -/
theorem the_light_of_grace_differs_from_the_virtues_derived_from_it
    {H : Type}
    (derivesFrom : H → H → Prop)
    (grace virtue : H)
    (origin : derivesFrom virtue grace)
    (priority : ∀ h, ¬ derivesFrom h h) :
    grace ≠ virtue := fun eq => priority virtue (eq ▸ origin)

/-- I-II.110.4. Aquinas reasons from the priority of supernatural life to its operations and from the corresponding priority of the essence to its powers. -/
theorem priority_to_the_powers_locates_grace_in_the_souls_essence
    {H S : Type}
    (subjectOf : H → S)
    (priorToPowers : S → Prop)
    (essence : S)
    (grace : H)
    (participation : priorToPowers (subjectOf grace))
    (subjectOrder : ∀ s, priorToPowers s → s = essence) :
    subjectOf grace = essence := subjectOrder (subjectOf grace) participation

end Aquinas.MoralEssenceOfGrace
