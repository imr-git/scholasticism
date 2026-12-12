import Scholasticism.Aquinas.AdorationAndSigns

namespace Aquinas.SacrificeAndSigns

/-- II-II.85.1, co.. The argument for a natural ground of sacrifice combines acknowledged dependence with the embodied mode of expressing it. -/
theorem sensible_offering_expresses_the_subjection_natural_reason_recognizes
    {P S : Type}
    (dependsOnHigher owesSign : P → Prop)
    (canOffer : P → S → Prop)
    (person : P)
    (need : dependsOnHigher person)
    (recognition : ∀ p, dependsOnHigher p → owesSign p)
    (expression : ∀ p, owesSign p → ∃ s, canOffer p s) :
    ∃ s, canOffer person s := expression person (recognition person need)

/-- II-II.85.2, co.. The outward sign takes its addressee from the spiritual offering of oneself to the origin of creation and end of beatitude. -/
theorem the_addressee_of_the_outward_sacrifice_follows_the_inward_offering
    {O P : Type}
    (outwardTo inwardTo : O → P → Prop)
    (creatorAndEnd : P → Prop)
    (god : P)
    (sign : ∀ offering p, outwardTo offering p → inwardTo offering p)
    (spiritual : ∀ offering p, inwardTo offering p → creatorAndEnd p)
    (unique : ∀ p, creatorAndEnd p → p = god) :
    ∀ offering p, outwardTo offering p → p = god := fun offering p h => unique p (spiritual offering p (sign offering p h))

/-- II-II.85.3, co.. An almsdeed has its own virtuous object and can also be offered for divine reverence. -/
theorem an_almsdeed_can_fall_under_the_extended_use_of_sacrifice
    {A : Type}
    (benefitsPoor referredToWorship broadlySacrificial : A → Prop)
    (gift : A)
    (need : benefitsPoor gift)
    (dedication : referredToWorship gift)
    (extended : ∀ a, referredToWorship a → broadlySacrificial a) :
    ∃ a, benefitsPoor a ∧ broadlySacrificial a := ⟨gift, need, extended gift dedication⟩

/-- II-II.85.4, co.. Aquinas distinguishes the inward obligation shared by all from the determinate sacrifices specified for persons under a law. -/
theorem a_universal_inward_offering_does_not_fix_each_outward_obligation
    {P : Type}
    (owesInward governedByPrecept owesSpecifiedRite : P → Prop)
    (subject : P)
    (common : ∀ p, owesInward p)
    (underLaw : governedByPrecept subject)
    (specification : ∀ p, governedByPrecept p → owesSpecifiedRite p) :
    owesInward subject ∧ owesSpecifiedRite subject := ⟨common subject, specification subject underLaw⟩

end Aquinas.SacrificeAndSigns
