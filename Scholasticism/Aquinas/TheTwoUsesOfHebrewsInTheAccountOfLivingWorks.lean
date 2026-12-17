import Scholasticism.Aquinas.TheOriginOfAWorkAndTheTwoReadingsOfDeadWorks

namespace Aquinas.TheTwoUsesOfHebrewsInTheAccountOfLivingWorks

/-- III.89.6, co.. Lombard’s gloss on Hebrews 6 distinguishes revived formerly good acts and abolished death-dealing sins. The Summa adds a third example in this context: a good in its kind, such as almsgiving, which lacks charity from its beginning. It differs from both the recovered good and the sin abolished as such. -/
theorem the_two_glosses_on_hebrews_and_the_case_of_an_uncharitable_almsdeed_supply_three_distinct_histories_of_a_dead_work
    {W : Type}
    (good sin alms : W)
    (goodSoil fromCharity aliveAtFirst interrupted revived killsSoul abolished : W → Prop)
    (sown : goodSoil good)
    (soil : ∀ w, goodSoil w → fromCharity w)
    (fault : ¬ fromCharity sin)
    (life : ∀ w, aliveAtFirst w ↔ fromCharity w)
    (laterSin : interrupted good)
    (restoration : ∀ w, aliveAtFirst w → interrupted w → revived w)
    (presupposition : ∀ w, revived w → aliveAtFirst w)
    (deathDealing : killsSoul sin)
    (penance : ∀ w, killsSoul w → abolished w)
    (origin : ¬ fromCharity alms)
    (goodInKind : ¬ killsSoul alms) :
    (revived good ∧ abolished sin ∧ ¬ revived sin) ∧ (¬ revived alms ∧ good ≠ alms ∧ sin ≠ alms) := by
  have h := Lombard.the_two_readings_of_dead_works_in_hebrews_concern_a_revived_good_and_an_abolished_sin_with_distinct_histories good sin goodSoil fromCharity aliveAtFirst interrupted revived killsSoul abolished sown soil fault life laterSin restoration presupposition deathDealing penance
  have never : ¬ revived alms := fun r => origin ((life _).1 (presupposition _ r))
  exact ⟨⟨h.1.2.2,h.2.1.2.1,h.2.1.2.2⟩,never,fun eq => never (eq ▸ h.1.2.2), fun eq => goodInKind (eq ▸ h.2.1.1)⟩

end Aquinas.TheTwoUsesOfHebrewsInTheAccountOfLivingWorks
