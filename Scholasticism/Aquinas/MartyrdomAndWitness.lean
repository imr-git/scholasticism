import Scholasticism.Aquinas.CourageAndReason

namespace Aquinas.MartyrdomAndWitness

/-- II-II.124.1, co.. Aquinas argues for witness by reference to remaining in a good of reason amid an opposing demand. -/
theorem steadfast_witness_to_truth_can_be_an_act_of_virtue
    {A : Type}
    (steadfastForTruth remainsInRationalGood virtuous : A → Prop)
    (testimony : A)
    (witness : steadfastForTruth testimony)
    (truth : ∀ a, steadfastForTruth a → remainsInRationalGood a)
    (good : ∀ a, remainsInRationalGood a → virtuous a) :
    virtuous testimony := good testimony (truth testimony witness)

/-- II-II.124.2, co.. Martyrdom is related to fortitude by the steadfast preservation of faith or justice despite imposed mortal danger. -/
theorem remaining_faithful_under_mortal_persecution_fits_the_proper_matter_of_fortitude
    {A : Type}
    (keepsFaithOrJustice enduresMortalDanger fortitudeAct : A → Prop)
    (witness : A)
    (steadfast : keepsFaithOrJustice witness)
    (suffering : enduresMortalDanger witness)
    (courage : ∀ a, keepsFaithOrJustice a → enduresMortalDanger a → fortitudeAct a) :
    fortitudeAct witness := courage witness steadfast suffering

/-- II-II.124.3, co.. Aquinas distinguishes enduring death considered in itself from bearing witness to love through that endurance. -/
theorem the_value_of_martyrdom_as_a_sign_depends_on_the_charity_it_expresses
    {A : Type}
    (enduresDeath expressesGreatCharity excellentAsSign : A → Prop)
    (testimony : A)
    (endurance : enduresDeath testimony)
    (love : expressesGreatCharity testimony)
    (sign : ∀ a, expressesGreatCharity a → excellentAsSign a) :
    ∃ a, enduresDeath a ∧ excellentAsSign a := ⟨testimony, endurance, sign testimony love⟩

/-- II-II.124.4, co.. Aquinas distinguishes witness to faith while still alive from his particular use of completed martyrdom. -/
theorem a_surviving_witness_does_not_meet_the_articles_strict_sense_of_martyrdom
    {A : Type}
    (completeMartyrdom lifeLost survives : A → Prop)
    (testimony : A)
    (definition : ∀ a, completeMartyrdom a → lifeLost a)
    (living : survives testimony)
    (exclusion : ∀ a, survives a → ¬ lifeLost a) :
    ¬ completeMartyrdom testimony := fun h => exclusion testimony living (definition testimony h)

/-- II-II.124.5, co.. John the Baptist exemplifies Aquinas’s inclusion of suffering for a virtuous act publicly related to faith. -/
theorem witness_by_a_just_deed_can_express_faith_without_a_verbal_denial_being_demanded
    {A : Type}
    (standsForJustice expressesFaith explicitCreedalDemand : A → Prop)
    (testimony : A)
    (justice : standsForJustice testimony)
    (profession : ∀ a, standsForJustice a → expressesFaith a)
    (circumstance : ¬ explicitCreedalDemand testimony) :
    ∃ a, expressesFaith a ∧ ¬ explicitCreedalDemand a := ⟨testimony, profession testimony justice, circumstance⟩

end Aquinas.MartyrdomAndWitness
