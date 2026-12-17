import Scholasticism.Aquinas.CharityAndJoy

namespace Aquinas.CharityAndPeace


/-- Concord describes the relation to other people. Peace also requires
the person's own desires to be capable of standing together. -/
def Peace {G : Type} (concord : Prop) (desires : G → Prop)
    (consistent : G → G → Prop) : Prop :=
  concord ∧ ∀ x y, desires x → desires y → consistent x y

/-- II-II.29.1, co. A single pair of incompatible desires prevents peace in the agent even when there is concord with others. -/
theorem outward_concord_can_coexist_with_inward_conflict
    {G : Type} (concord : Prop) (desires : G → Prop) (consistent : G → G → Prop)
    (a b : G) (agreed : concord) (one : desires a) (other : desires b)
    (conflict : ¬ consistent a b) :
    concord ∧ ¬ Peace concord desires consistent :=
  ⟨agreed, fun peace => conflict (peace.2 a b one other)⟩

/-- II-II.29.2, co.. Aquinas derives the desire for unobstructed attainment from the agent’s desire to attain the end, including obstacles from conflicting appetites. -/
theorem seeking_an_end_extends_to_removing_the_obstacles_to_it
    {P G O : Type}
    (seeks : P → G → Prop)
    (blocks : O → G → Prop)
    (wantsRemoved : P → O → Prop)
    (person : P)
    (endGood : G)
    (obstruction : O)
    (desire : seeks person endGood)
    (obstacle : blocks obstruction endGood)
    (attainment : ∀ p g obstacle, seeks p g → blocks obstacle g → wantsRemoved p obstacle) :
    wantsRemoved person obstruction := attainment person endGood obstruction desire obstacle

/-- II-II.29.3, co. In Aquinas’s argument love of God orders desires to one end and love of neighbor produces concord with the other person. -/
theorem common_final_order_and_love_of_neighbor_supply_the_two_conditions_of_peace
    {G : Type} (concord : Prop) (desires ordered : G → Prop) (consistent : G → G → Prop)
    (neighborLove : concord)
    (wholeHeart : ∀ x, desires x → ordered x)
    (harmony : ∀ x y, ordered x → ordered y → consistent x y) :
    Peace concord desires consistent :=
  ⟨neighborLove, fun x y hx hy => harmony x y (wholeHeart x hx) (wholeHeart y hy)⟩

/-- II-II.29.4, co.. The distinct effect of peace requires no distinct virtue when it follows from love by the same formal reason. -/
theorem peace_can_be_the_act_of_the_same_habit_that_produces_love
    {V A : Type}
    (produces : V → A → Prop)
    (follows sharedReason : A → A → Prop)
    (charity : V)
    (love peace : A)
    (loving : produces charity love)
    (effect : follows peace love)
    (sameGround : sharedReason peace love)
    (oneVirtue : ∀ v a b, produces v a → follows b a → sharedReason b a → produces v b) :
    produces charity peace := CharityAndJoy.joy_can_proceed_from_the_habit_that_already_gives_love produces follows sharedReason charity love peace loving effect sameGround oneVirtue

end Aquinas.CharityAndPeace
