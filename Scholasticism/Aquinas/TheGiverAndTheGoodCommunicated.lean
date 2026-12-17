import Scholasticism.Aquinas.ThePsalmOfRemembranceAndHopeDeferred

namespace Aquinas.TheGiverAndTheGoodCommunicated

/-- I-II.32.6 s.c., co. Loving the recipient supplies one way of
enjoying the effect. The same gift belongs to distinct people in
different respects. Love need not transfer ownership to the giver. -/
theorem a_giver_can_enjoy_the_friends_good_as_an_effect_while_the_friend_owns_the_gift
    {P G : Type} (gives : P → P → G → Prop) (friend : P → P → Prop)
    (esteems enjoys owns : P → G → Prop) (giver recipient : P) (gift : G)
    (love : friend giver recipient) (gave : gives giver recipient gift)
    (union : ∀ p q g, friend p q → gives p q g → esteems p g)
    (response : ∀ p g, esteems p g → enjoys p g)
    (transfer : ∀ p q g, gives p q g → owns q g ∧ ¬ owns p g) :
    enjoys giver gift ∧ owns recipient gift ∧ ¬ owns giver gift :=
  ⟨MoralDelightCauses.beneficence_toward_a_friend_can_delight gives friend esteems enjoys
    giver recipient gift love gave union response, transfer giver recipient gift gave⟩

/-- I-II.32.6 co. A hoped-for return gives a second ground independent
of already having received a return. Delayed payment can still be a burden. -/
theorem hoped_for_recompense_can_gladden_the_giver_before_any_return_is_received
    {G : Type} (returnGood : G) (hopesFromGod hopesFromPeople hopes waits received glad grieves : G → Prop)
    (source : hopesFromGod returnGood ∨ hopesFromPeople returnGood)
    (expectation : ∀ g, hopesFromGod g ∨ hopesFromPeople g → hopes g)
    (delay : waits returnGood) (absent : ¬ received returnGood)
    (prospect : ∀ g, hopes g → glad g) (burden : ∀ g, waits g → ¬ received g → grieves g) :
    glad returnGood ∧ grieves returnGood ∧ ¬ received returnGood :=
  let joined := ThePsalmOfRemembranceAndHopeDeferred.hope_can_gladden_through_an_estimate_and_afflict_through_delay_in_the_same_person
    returnGood hopes waits received glad grieves (expectation returnGood source) delay absent prospect burden
  ⟨joined.1, joined.2.1, joined.2.2.1⟩

/-- I-II.32.6 co. Ability to communicate a good, a liberal habit and
acting at the instance of someone loved are distinct possible principles. -/
theorem a_generous_disposition_or_a_beloved_motive_can_explain_giving_even_when_no_reward_is_expected
    {A : Type} (a : A) (expressesPower habitual forBeloved seeksReward enjoys : A → Prop)
    (principle : expressesPower a ∨ habitual a ∨ forBeloved a) (free : ¬ seeksReward a)
    (communication : ∀ b, expressesPower b → enjoys b)
    (congenial : ∀ b, habitual b → enjoys b) (service : ∀ b, forBeloved b → enjoys b) :
    (enjoys a ∧ ¬ seeksReward a) ∧ ¬ (∀ b, enjoys b → seeksReward b) := by
  have joy := principle.elim (communication a) (fun h => h.elim (congenial a) (service a))
  exact ⟨⟨joy,free⟩, fun law => free (law a joy)⟩

/-- I-II.32.6 arg. 1-2 and ad 1-2. Two positive gifts from identical
holdings separate a gift within measure from a gift that depletes what is due. -/
theorem giving_away_a_positive_quantity_need_not_reduce_ones_goods_below_a_due_reserve :
    ∃ stock reserve moderate excessive : Nat,
      (0 < moderate ∧ moderate < excessive ∧ excessive ≤ stock) ∧
      (stock - moderate < stock ∧ reserve ≤ stock - moderate) ∧
      (stock - excessive < reserve) ∧
      ¬ (∀ g, 0 < g → g ≤ stock → stock - g < reserve) := by
  refine ⟨10,5,3,8,by decide,by decide,by decide,?_⟩
  exact fun law => (by decide : ¬ ((10 : Nat) - 3 < 5)) (law 3 (by decide) (by decide))

/-- I-II.32.6 ad 3. The pleasure in correcting someone can arise from
perceived superiority or from an actual service. One can occur without the other. -/
theorem the_correctors_estimate_of_wisdom_and_the_benefit_to_the_pupil_are_separable :
    ∃ (corrects estimates helps delights : Bool → Prop),
      (∀ a, corrects a → (estimates a ∨ helps a) → delights a) ∧
      (corrects false ∧ estimates false ∧ ¬ helps false ∧ delights false) ∧
      (corrects true ∧ ¬ estimates true ∧ helps true ∧ delights true) := by
  refine ⟨fun _ => True,fun a => a = false,fun a => a = true,fun _ => True,fun _ _ _ => trivial,
    ⟨trivial,rfl,by decide,trivial⟩,⟨trivial,by decide,rfl,trivial⟩⟩

/-- I-II.32.6 arg. 3, ad 3. A hope of victory and the appearance of
removing a humiliation can present goods to the agent. Neither explanation
requires treating the other's damage, precisely as damage, as the source. -/
theorem victory_and_apparent_redress_explain_distinct_pleasures_without_establishing_joy_in_harm_as_such
    {A : Type} (contest retaliation : A) (expectsVictory seesRedress perceivesGood enjoys : A → Prop)
    (game : expectsVictory contest) (anger : seesRedress retaliation)
    (excellence : ∀ a, expectsVictory a → perceivesGood a)
    (release : ∀ a, seesRedress a → perceivesGood a) (appetite : ∀ a, perceivesGood a → enjoys a) :
    enjoys contest ∧ enjoys retaliation ∧
    ∃ (appearsGood pleasure enjoysHarm : Bool → Prop), (∀ a, appearsGood a → pleasure a) ∧
      pleasure true ∧ ¬ enjoysHarm true := by
  exact ⟨appetite contest (excellence contest game),appetite retaliation (release retaliation anger),
    fun _ => True,fun _ => True,fun _ => False,fun _ _ => trivial,trivial,id⟩

end Aquinas.TheGiverAndTheGoodCommunicated
