import Scholasticism.Aquinas.PetitionAndPrayer

namespace Aquinas.AdorationAndSigns

/-- II-II.84.1, co.. Directing a reverential act to God brings that act within religion’s proper object. -/
theorem adoration_is_specified_by_the_recipient_of_reverence
    {A P : Type}
    (reveres : A → P → Prop)
    (belongsToReligion : A → Prop)
    (worship : A)
    (god : P)
    (recipient : reveres worship god)
    (properHonor : ∀ a, reveres a god → belongsToReligion a) :
    ∃ a, reveres a god ∧ belongsToReligion a := ⟨worship, recipient, properHonor worship recipient⟩

/-- II-II.84.2, co.. The earlier account of an exterior sign and interior reverence applies to bodily adoration. -/
theorem the_sensible_gesture_can_recall_the_worshipper_to_inner_reverence
    {S P : Type}
    (perceived evokesAttention : P → S → Prop)
    (inwardReverence : P → Prop)
    (worshipper : P)
    (gesture : S)
    (sense : perceived worshipper gesture)
    (recollection : ∀ p s, perceived p s → evokesAttention p s)
    (disposition : ∀ p s, evokesAttention p s → inwardReverence p) :
    inwardReverence worshipper := Aquinas.ReligionAsVirtue.an_outward_sign_can_dispose_the_person_to_inward_reverence perceived evokesAttention inwardReverence worshipper gesture sense recollection disposition

/-- II-II.84.3, co.. A bodily act takes place somewhere while the worshipper understands its divine object as unconfined. -/
theorem location_of_a_bodily_sign_does_not_locate_its_divine_object
    {A L : Type}
    (locatedAt : A → L → Prop)
    (objectConfinedTo : A → L → Prop)
    (gesture : A)
    (place : L)
    (bodily : locatedAt gesture place)
    (divine : ∀ l, ¬ objectConfinedTo gesture l) :
    ¬ (∀ a l, locatedAt a l → objectConfinedTo a l) := fun h => divine place (h gesture place bodily)

end Aquinas.AdorationAndSigns
