import Scholasticism.Aquinas.MoralConditions

namespace Aquinas.MoralAcquisition

/-- I-II.5.1. Intellectual and appetitive reach make a human capable of the perfect good. -/
theorem capacity_for_happiness
    {P G : Type}
    (grasps desires withinCapacity : P → G → Prop)
    (canBeHappy : P → Prop)
    (p : P)
    (completeGood : G)
    (intellect : grasps p completeGood)
    (appetite : desires p completeGood)
    (capacity : ∀ x g, grasps x g → desires x g → withinCapacity x g)
    (attainment : ∀ x, withinCapacity x completeGood → canBeHappy x) :
    canBeHappy p := attainment p (capacity p completeGood intellect appetite)

/-- I-II.5.2. An identical object of happiness admits differing degrees of enjoyment in the recipients. -/
theorem one_object_unequal_fruition
    {P G : Type}
    (object : P → G)
    (betterDisposed enjoysMore happier : P → P → Prop)
    (god : G)
    (p other : P)
    (common : ∀ x, object x = god)
    (difference : betterDisposed p other)
    (receptivity : ∀ x y, betterDisposed x y → enjoysMore x y)
    (fruition : ∀ x y, enjoysMore x y → happier x y) :
    object p = object other ∧ happier p other := ⟨(common p).trans (common other).symm, fruition p other (receptivity p other difference)⟩

/-- I-II.5.3. Desire for permanent possession exceeds the transitory goods of present life. -/
theorem mortality_leaves_desire_unfulfilled
    {P G : Type}
    (present perfect : P → Prop)
    (wantsLasting keeps : P → G → Prop)
    (life : G)
    (p : P)
    (mortal : ∀ x, present x → ¬ keeps x life)
    (nature : wantsLasting p life)
    (satiety : ∀ x g, perfect x → wantsLasting x g → keeps x g)
    (here : present p) :
    ¬ perfect p := fun h => mortal p here (satiety p life h nature)

/-- I-II.5.4. Security against loss must be true because intellectual error would itself be an evil. -/
theorem security_of_perfect_happiness
    {P : Type}
    (happy assured canLose error : P → Prop)
    (p : P)
    (security : ∀ x, happy x → assured x)
    (falsity : ∀ x, assured x → canLose x → error x)
    (noEvil : ∀ x, happy x → ¬ error x)
    (h : happy p) :
    ¬ canLose p := fun loss => noEvil p h (falsity p (security p h) loss)

/-- I-II.5.5. Natural cognition takes the mode of the created knower, which the divine essence exceeds. -/
theorem nature_cannot_attain_vision
    {P : Type}
    (creature naturalHappiness seesNaturally withinCreatedMode : P → Prop)
    (p : P)
    (created : creature p)
    (natural : ∀ x, creature x → seesNaturally x → withinCreatedMode x)
    (exceeds : ∀ x, creature x → ¬ withinCreatedMode x)
    (vision : ∀ x, naturalHappiness x → seesNaturally x) :
    ¬ naturalHappiness p := fun h => exceeds p created (natural p created (vision p h))

/-- I-II.5.6. The power of a creature ends at the boundary of created nature. -/
theorem only_god_confers_perfect_happiness
    {Agent Good : Type}
    (creature : Agent → Prop)
    (naturalEffect : Good → Prop)
    (confers : Agent → Good → Prop)
    (source god : Agent)
    (happiness : Good)
    (division : source = god ∨ creature source)
    (bounds : ∀ x g, creature x → confers x g → naturalEffect g)
    (aboveNature : ¬ naturalEffect happiness)
    (gives : confers source happiness) :
    source = god := division.resolve_right (fun c => aboveNature (bounds source happiness c gives))

/-- I-II.5.7. In the order of divine wisdom only a natural possessor of perfect good has it without movement. -/
theorem preceding_action_in_the_ordained_order
    {P : Type}
    (creature natural attains priorAct : P → Prop)
    (p : P)
    (orderOfWisdom : ∀ x, attains x → ¬ priorAct x → natural x)
    (beyond : ∀ x, creature x → ¬ natural x)
    (c : creature p)
    (h : attains p) :
    priorAct p := Classical.byContradiction (fun noAct => beyond p c (orderOfWisdom p h noAct))

/-- I-II.5.8. Universal desire for fulfillment coexists with failure to recognize or specifically choose its actual object. -/
theorem desire_under_two_descriptions
    {P : Type}
    (wantsFullness wantsHappiness knowsObject wantsObject : P → Prop)
    (appetite : ∀ x, wantsFullness x)
    (formal : ∀ x, wantsFullness x → wantsHappiness x)
    (cognition : ∀ x, wantsObject x → knowsObject x)
    (ignorant : ∃ x, ¬ knowsObject x) :
    (∀ x, wantsHappiness x) ∧ (∃ x, ¬ wantsObject x) := by
  obtain ⟨p, hp⟩ := ignorant
  exact ⟨fun x => formal x (appetite x), p, fun h => hp (cognition p h)⟩

end Aquinas.MoralAcquisition
