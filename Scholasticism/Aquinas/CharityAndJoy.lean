import Scholasticism.Aquinas.CharityAndLoving

namespace Aquinas.CharityAndJoy

/-- II-II.28.1, co.. Benevolence gives a reason to rejoice in the good retained by the beloved, a principle Aquinas applies to immutable divine goodness. -/
theorem the_continued_good_of_a_beloved_explains_joy_even_at_a_distance
    {P G : Type}
    (wishesGood rejoicesIn : P → G → Prop)
    (preserved : G → Prop)
    (lover : P)
    (divineGood : G)
    (love : wishesGood lover divineGood)
    (immutability : preserved divineGood)
    (joy : ∀ p g, wishesGood p g → preserved g → rejoicesIn p g) :
    rejoicesIn lover divineGood := joy lover divineGood love immutability

/-- II-II.28.2, co.. The obstacle concerns participation in the good, allowing joy in the divine good itself and sorrow over that obstacle. -/
theorem joy_in_divine_goodness_and_sorrow_at_impaired_participation_can_coexist
    {P : Type}
    (rejoicesInGod obstructedParticipation sorrowForObstacle : P → Prop)
    (person : P)
    (joy : rejoicesInGod person)
    (hindrance : obstructedParticipation person)
    (love : ∀ p, obstructedParticipation p → sorrowForObstacle p) :
    rejoicesInGod person ∧ sorrowForObstacle person := ⟨joy, love person hindrance⟩

/-- II-II.28.3, co.. If all the desires of the blessed person are fulfilled, there is no desire remaining whose frustration could detract from fullness in the recipient. -/
theorem fullness_of_joy_in_the_recipient_requires_no_unsatisfied_desire
    {G : Type}
    (desires attained : G → Prop)
    (fulfillment : ∀ g, desires g → attained g) :
    ¬ (∃ g, desires g ∧ ¬ attained g) := fun ⟨g, wishes, absent⟩ => absent (fulfillment g wishes)

/-- II-II.28.4, co.. The presence of the loved good gives a further act of the same habit, so a second habit need not be postulated to explain this act. -/
theorem joy_can_proceed_from_the_habit_that_already_gives_love
    {H A : Type}
    (produces : H → A → Prop)
    (followsFrom : A → A → Prop)
    (sameGround : A → A → Prop)
    (charity : H)
    (love joy : A)
    (origin : produces charity love)
    (sequel : followsFrom joy love)
    (oneGround : sameGround joy love)
    (continuity : ∀ h a b, produces h a → followsFrom b a → sameGround b a → produces h b) :
    produces charity joy := continuity charity love joy origin sequel oneGround

end Aquinas.CharityAndJoy
