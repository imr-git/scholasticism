import Scholasticism.Aquinas.MoralVirtuesInGlory
import Scholasticism.Aquinas.TheFourConditionsOfAHopedForGood

namespace Aquinas.ThePurchaseWithinReachAndTheFearThatRemains

/-- I-II.67.4 arg. 1, s.c., co., ad 1. The object of theological hope
is already enjoyed by the blessed. Moral virtue can order an appetite
concerning a good already possessed. The two acts therefore diverge. -/
theorem ordering_appetite_toward_a_possessed_good_can_remain_when_hope_terminates
    {P G : Type} (hopes possesses enjoys : P → G → Prop) (ordered : P → Prop) (p : P) (g : G)
    (fruition : enjoys p g) (possession : ∀ x o, enjoys x o → possesses x o)
    (future : ∀ x o, hopes x o → ¬ possesses x o) (rightOrder : ordered p) :
    (ordered p ∧ possesses p g) ∧ ¬ hopes p g := by
  exact ⟨⟨rightOrder, possession p g fruition⟩,
    MoralVirtuesInGlory.attainment_of_the_hoped_for_end_terminates_hope
      hopes possesses enjoys p g fruition possession future⟩

/-- I-II.67.4 co. Becoming white ceases once the corresponding potency
is fully actualized. The conclusion pertains to the one term of motion. -/
theorem completion_ends_a_movement_toward_its_own_term
    {S G : Type} (moving complete : S → G → Prop) (s : S) (g : G)
    (motion : ∀ a b, moving a b → ¬ complete a b) (attained : complete s g) :
    ¬ moving s g ∧ ¬ (∀ x, complete s x → moving s x) :=
  ⟨fun moves => motion _ _ moves attained, fun all => motion _ _ (all _ attained) attained⟩

/-- I-II.67.4 arg. 2 and ad 2. Reverence and fear of separation are
different acts of filial fear. Penal fear and fear of separation both
need a possible evil under the relevant description. -/
theorem reverence_can_remain_without_servile_fear_or_fear_of_separation
    (reveres fearsPenalty fearsSeparation penaltyPossible separationPossible : Prop)
    (filial : reveres) (secure : ¬ penaltyPossible ∧ ¬ separationPossible)
    (servile : fearsPenalty → penaltyPossible) (estrangement : fearsSeparation → separationPossible) :
    (reveres ∧ ¬ fearsPenalty ∧ ¬ fearsSeparation) ∧ ¬ (reveres → fearsSeparation) := by
  have safe := fun fear => secure.2 (estrangement fear)
  exact ⟨⟨filial, fun fear => secure.1 (servile fear), safe⟩, fun all => safe (all filial)⟩

/-- I-II.67.4 ad 2. In the account of the damned a later punishment can
be expected, although the hope of escape required for proper fear is
absent. Distinguish succession of penalties from the definition of fear. -/
theorem expecting_a_later_penalty_is_weaker_than_fearing_with_hope_of_escape
    {T : Type} (after : T → T → Prop) (penalty : T → Prop) (now later : T)
    (expects : T → Prop) (strictFear hopeOfEscape : Prop) (succeeds : after later now)
    (evil : penalty later) (anticipates : ∀ t, after t now → penalty t → expects t)
    (proper : strictFear → hopeOfEscape) (noEscape : ¬ hopeOfEscape) :
    (∃ t, after t now ∧ expects t) ∧ ¬ strictFear :=
  ⟨⟨later, succeeds, anticipates later succeeds evil⟩, fun fear => noEscape (proper fear)⟩

/-- I-II.67.4 arg. 3 and ad 3. Desire for bodily glory survives the
attainment of beatitude in the soul. Infallible causation removes the
condition of difficulty, as when enough silver puts a purchase within
one's immediate power. A created bodily good is also distinct from God. -/
theorem desire_for_bodily_glory_needs_neither_kind_of_hope
    {G : Type} (god body : G) (different : body ≠ god)
    (desires theological ordinary difficult secured : G → Prop)
    (longing : desires body) (given : secured body)
    (properObject : ∀ g, theological g → g = god)
    (arduous : ∀ g, ordinary g → difficult g) (inHand : ∀ g, secured g → ¬ difficult g) :
    desires body ∧ ¬ theological body ∧ ¬ ordinary body :=
  ⟨longing, fun h => different (properObject _ h), fun h => inHand _ given (arduous _ h)⟩

/-- I-II.67.4 ad 3. A readily attainable future good already has the
difficulty condition missing. The earlier analysis of the passion of
hope rules out the general conversion of desire into hope. -/
theorem an_available_purchase_refutes_the_conversion_of_future_desire_into_hope
    {G : Type} (wanted hoped difficult futureGood possible : G → Prop) (prize purchase : G)
    (hope : hoped prize) (willBuy : wanted purchase) (ready : futureGood purchase ∧ ¬ difficult purchase)
    (marks : ∀ g, hoped g → futureGood g ∧ difficult g ∧ possible g)
    (prior : ∀ g, hoped g → wanted g) :
    (wanted purchase ∧ ¬ hoped purchase) ∧ ¬ (∀ g, wanted g → futureGood g → hoped g) := by
  have result := TheFourConditionsOfAHopedForGood.desire_and_hope_can_share_a_prize_while_only_desire_reaches_the_easy_good
    wanted hoped difficult futureGood possible prize purchase hope willBuy ready marks prior
  exact ⟨result.2.1, fun all => result.2.1.2 (all purchase willBuy ready.1)⟩

/-- I-II.67.4 arg. 3, ad 3. Freedom from weariness in the good already enjoyed can be modeled by welcome throughout every occasion, even when that good is never unpossessed. The interpretation of hunger does not imply a new future acquisition. -/
theorem an_enjoyed_good_can_be_welcomed_continually_without_remaining_future
    {G : Type} (good : G) :
    ∃ (welcomes possesses : Nat → G → Prop),
      (∀ t, welcomes t good ∧ possesses t good) ∧
      ¬ (∀ t g, welcomes t g → ¬ possesses t g) :=
  ⟨fun _ g => g = good, fun _ g => g = good, fun _ => ⟨rfl,rfl⟩,
    fun rule => rule 0 good rfl rfl⟩

end Aquinas.ThePurchaseWithinReachAndTheFearThatRemains
