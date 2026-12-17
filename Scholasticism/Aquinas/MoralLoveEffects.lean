import Scholasticism.Aquinas.MoralLoveCauses

namespace Aquinas.MoralLoveEffects

/-- I-II.28.1. Love unites the affections and seeks an absent friend’s real presence. -/
theorem affective_union_and_sought_presence
    {P : Type}
    (loves affectivelyUnited absent desiresPresence seeksPresence : P → P → Prop)
    (p q : P)
    (love : loves p q)
    (away : absent p q)
    (bond : ∀ x y, loves x y → affectivelyUnited x y)
    (presence : ∀ x y, affectivelyUnited x y → absent x y → desiresPresence x y)
    (pursuit : ∀ x y, desiresPresence x y → seeksPresence x y) :
    affectivelyUnited p q ∧ seeksPresence p q := by
  have union := bond p q love
  exact ⟨union, pursuit p q (presence p q union away)⟩

/-- I-II.28.2. A friend regarded as another self has goods that enter into the lover’s concern. -/
theorem friend_goods_are_treated_as_ones_own
    {P G : Type}
    (friend anotherSelf : P → P → Prop)
    (possesses caresFor : P → G → Prop)
    (p q : P)
    (g : G)
    (friendship : friend p q)
    (property : possesses q g)
    (identity : ∀ x y, friend x y → anotherSelf x y)
    (affection : ∀ x y z, anotherSelf x y → possesses y z → caresFor x z) :
    caresFor p g := affection p q g (identity p q friendship) property

/-- I-II.28.3. Friendship tends to the friend’s good for the friend’s own sake and accordingly exceeds a mere wish to possess something for oneself. -/
theorem friendship_goes_beyond_self_interest
    {P G : Type}
    (wishesFor seeksOnlyForSelf : P → G → P → Prop)
    (p q : P)
    (good : G)
    (friend : wishesFor p good q)
    (other : p ≠ q)
    (exclusive : ∀ x g y, seeksOnlyForSelf x g y → wishesFor x g y → x = y) :
    ¬ seeksOnlyForSelf p good q := fun h => other (exclusive p good q h friend)

/-- I-II.28.4. Intense friendship directs resistance toward what threatens the beloved’s good. -/
theorem zeal_for_a_friend_resists_what_harms_them
    {P G E : Type}
    (ardentlyWillsFor : P → G → P → Prop)
    (movesStrongly : P → G → Prop)
    (harms : E → G → Prop)
    (resists : P → E → Prop)
    (lover friend : P)
    (good : G)
    (obstruction : E)
    (love : ardentlyWillsFor lover good friend)
    (obstacle : harms obstruction good)
    (appetite : ∀ x g y, ardentlyWillsFor x g y → movesStrongly x g)
    (opposition : ∀ x g e, movesStrongly x g → harms e g → resists x e) :
    ∃ g, harms obstruction g ∧ resists lover obstruction := ⟨good, obstacle, opposition lover good obstruction (appetite lover good friend love) obstacle⟩

/-- I-II.28.5. The disposition produced by love perfects with a fitting object and harms with an unfitting one. -/
theorem love_perfects_or_injures_by_its_object
    {P G : Type}
    (loves fitting adapted improves harms : P → G → Prop)
    (p : P)
    (g h : G)
    (goods : loves p g ∧ fitting p g)
    (inappropriate : loves p h ∧ ¬ fitting p h)
    (adaptation : ∀ x y, loves x y → adapted x y)
    (help : ∀ x y, adapted x y → fitting x y → improves x y)
    (deterioration : ∀ x y, adapted x y → ¬ fitting x y → harms x y) :
    improves p g ∧ harms p h := ⟨help p g (adaptation p g goods.1) goods.2, deterioration p h (adaptation p h inappropriate.1) inappropriate.2⟩

/-- I-II.28.6. Every agent acts for an end and that end bears the character of a loved good for the agent. -/
theorem all_agency_has_a_loved_end
    {P Act G : Type}
    (acts : P → Act → Prop)
    (forEnd : P → Act → G → Prop)
    (loved : P → G → Prop)
    (p : P)
    (a : Act)
    (motion : acts p a)
    (finalCause : ∀ x y, acts x y → ∃ g, forEnd x y g)
    (affection : ∀ x y g, forEnd x y g → loved x g) :
    ∃ g, forEnd p a g ∧ loved p g := by
  obtain ⟨g, endOfAction⟩ := finalCause p a motion
  exact ⟨g, endOfAction, affection p a g endOfAction⟩

end Aquinas.MoralLoveEffects
