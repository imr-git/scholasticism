import Scholasticism.Aquinas.AmbitionAndHonor

namespace Aquinas.VaingloryAndManifestation

/-- II-II.132.1, co.. The first kind of vanity in glory concerns what is glorified, independently of recognition by an audience. -/
theorem seeking_recognition_of_a_nonexistent_good_fails_even_if_recognition_occurs
    {G : Type}
    (recognized possessed soundObjectOfGlory : G → Prop)
    (excellence : G)
    (reputation : recognized excellence)
    (absent : ¬ possessed excellence)
    (reality : ∀ g, soundObjectOfGlory g → possessed g) :
    ∃ g, recognized g ∧ ¬ soundObjectOfGlory g := ⟨excellence, reputation, fun h => absent (reality excellence h)⟩

/-- II-II.132.2, co.. Since honor and praise can make a good known, their right measure also bears upon the resulting glory. -/
theorem magnanimity_has_a_relation_to_glory_through_honor_and_praise
    {A : Type}
    (honorOrPraise makesExcellenceKnown occasionsGlory : A → Prop)
    (acclaim : A)
    (honor : honorOrPraise acclaim)
    (publicity : ∀ a, honorOrPraise a → makesExcellenceKnown a)
    (manifestation : ∀ a, makesExcellenceKnown a → occasionsGlory a) :
    occasionsGlory acclaim := manifestation acclaim (publicity acclaim honor)

/-- II-II.132.3, co.. Aquinas distinguishes vain desire as such from an intention willing to prefer human glory to the love of God. -/
theorem the_end_sought_in_glory_can_place_it_in_conflict_with_charity
    {A : Type}
    (prefersGloryToGod opposedToCharity graveByEnd : A → Prop)
    (desire : A)
    (preference : prefersGloryToGod desire)
    (charity : ∀ a, prefersGloryToGod a → opposedToCharity a)
    (gravity : ∀ a, opposedToCharity a → graveByEnd a) :
    graveByEnd desire := gravity desire (charity desire preference)

/-- II-II.132.4, co.. Aquinas explains Gregory’s count of vainglory among capital vices by the attractiveness of public recognition. -/
theorem manifested_excellence_can_become_an_end_organizing_many_other_faults
    {A : Type}
    (aimsAtRecognition servesVainglory : A → Prop)
    (boasting disobedience : A)
    (first : aimsAtRecognition boasting)
    (second : aimsAtRecognition disobedience)
    (commonEnd : ∀ a, aimsAtRecognition a → servesVainglory a) :
    servesVainglory boasting ∧ servesVainglory disobedience := ⟨commonEnd boasting first, commonEnd disobedience second⟩

/-- II-II.132.5, co.. Aquinas distinguishes boastful manifestation from such indirect means as obstinacy or contention. -/
theorem the_display_of_excellence_can_be_sought_directly_or_by_refusing_to_yield
    {A : Type}
    (directDisplay resistsAnother servesDisplay : A → Prop)
    (boast obstinacy : A)
    (direct : directDisplay boast)
    (indirect : resistsAnother obstinacy)
    (publicity : ∀ a, directDisplay a → servesDisplay a)
    (refusal : ∀ a, resistsAnother a → servesDisplay a) :
    servesDisplay boast ∧ servesDisplay obstinacy := ⟨publicity boast direct, refusal obstinacy indirect⟩

end Aquinas.VaingloryAndManifestation
