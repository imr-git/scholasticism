import Scholasticism.Aquinas.JusticeAndDerision

namespace Aquinas.JusticeAndCursing

/-- II-II.76.1, co.. Aquinas distinguishes a declaration about a harm from a wish or command that the harm occur. -/
theorem predicting_an_evil_and_wishing_it_are_distinct_acts_of_speech
    {A : Type}
    (foretells wishesHarm : A → Prop)
    (warning : A)
    (prediction : foretells warning)
    (goodwill : ¬ wishesHarm warning) :
    ¬ (∀ a, foretells a → wishesHarm a) := fun h => goodwill (h warning prediction)

/-- II-II.76.2, co.. Aquinas reads the locative language of a scriptural curse in relation to a human event associated with the place. -/
theorem the_biblical_reference_to_a_place_can_concern_what_happened_there
    {L E : Type}
    (siteOf : E → L)
    (lamented : E → Prop)
    (associatesWithLament : L → Prop)
    (event : E)
    (place : L)
    (occurrence : siteOf event = place)
    (loss : lamented event)
    (relation : ∀ e, lamented e → associatesWithLament (siteOf e)) :
    associatesWithLament place := occurrence ▸ relation event loss

/-- II-II.76.3, co.. Aquinas makes deliberately wishing another person evil contrary to the love that wills their good. -/
theorem deliberately_willing_anothers_harm_conflicts_with_charitable_goodwill
    {A : Type}
    (willsHarm seeksNeighborsGood charitable : A → Prop)
    (act : A)
    (illWill : willsHarm act)
    (opposition : ∀ a, willsHarm a → ¬ seeksNeighborsGood a)
    (charity : ∀ a, charitable a → seeksNeighborsGood a) :
    ¬ charitable act := fun h => opposition act illWill (charity act h)

/-- II-II.76.4, co.. The stated comparison between blame and penalty supposes that the mode of speaking is held fixed. -/
theorem both_the_kind_of_evil_and_the_mode_of_speech_enter_the_comparison
    {A : Type}
    (sameMode concernsGreaterEvil graverInKind : A → A → Prop)
    (first second : A)
    (mode : sameMode first second)
    (objects : concernsGreaterEvil first second)
    (comparison : ∀ a b, sameMode a b → concernsGreaterEvil a b → graverInKind a b) :
    graverInKind first second := comparison first second mode objects

end Aquinas.JusticeAndCursing
