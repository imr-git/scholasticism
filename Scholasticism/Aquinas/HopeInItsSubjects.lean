import Scholasticism.Aquinas.HopeAndItsObject

namespace Aquinas.HopeInItsSubjects

/-- II-II.18.1, co.. An eliciting power confined to sensible goods cannot be the subject of an act whose object exceeds that domain. -/
theorem divine_good_exceeds_the_scope_of_sense_appetite
    {P G : Type}
    (reaches : P → G → Prop)
    (sensible : G → Prop)
    (senseAppetite : P)
    (divineGood : G)
    (sensoryRange : ∀ g, reaches senseAppetite g → sensible g)
    (transcendence : ¬ sensible divineGood) :
    ¬ reaches senseAppetite divineGood := fun h => transcendence (sensoryRange divineGood h)

/-- II-II.18.2, co. Beatitude already enjoyed cannot remain a future good under the same description. -/
theorem present_possession_excludes_hope_under_the_same_description
    {G : Type} (p : HopeAndItsObject.Prospect G) (g : G)
    (possessed : G → Prop) (enjoyment : possessed g)
    (presence : ∀ x, possessed x → ¬ p.future x) :
    ¬ HopeAndItsObject.HopeObject p g :=
  fun h => presence g enjoyment h.2.1

/-- II-II.18.3, co. Aquinas employs a second feature of the same object to distinguish a future end judged impossible from a future end judged attainable. -/
theorem an_apprehended_impossibility_excludes_the_act_of_hope
    {G : Type} (p : HopeAndItsObject.Prospect G) (g : G)
    (unattainable : ¬ p.possible g) :
    ¬ HopeAndItsObject.HopeObject p g :=
  fun h => unattainable h.2.2.2

/-- II-II.18.4, co.. The certitude of the faith directing an appetitive act supplies a derivative certitude of its tendency toward the end. -/
theorem hope_can_participate_in_the_certainty_of_its_guide
    {A G : Type}
    (guidedBy : A → G → Prop)
    (certainGuide : G → Prop)
    (certainTendency : A → Prop)
    (hoping : A)
    (faith : G)
    (direction : guidedBy hoping faith)
    (warrant : certainGuide faith)
    (participation : ∀ a g, guidedBy a g → certainGuide g → certainTendency a) :
    certainTendency hoping := participation hoping faith direction warrant

end Aquinas.HopeInItsSubjects
