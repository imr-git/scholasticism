import Scholasticism.Aquinas.CharityAndOrder
import Scholasticism.Aquinas.TheSoulAndItsObject

namespace Aquinas.OnesShareInBeatitudeAndTheGoodLovedInFriendship

/-- I–II.2.7 ad 2 and the deferred question in II–II.26.3. Wishing happiness for oneself specifies a beneficiary. The order between one's share and the good in which one shares requires a further premise of participation. -/
theorem wishing_for_ones_own_beatitude_gives_no_priority_to_ones_share_over_the_good_in_which_one_shares
    {Good : Type} (self ownBeatitude commonGood : Good) (wishes : Good → Good → Good → Prop)
    (groundedIn prior : Good → Good → Prop) (wish : wishes self self ownBeatitude)
    (participation : groundedIn ownBeatitude commonGood)
    (order : ∀ x y, groundedIn x y → prior y x) (asymmetry : ∀ x y, prior x y → ¬ prior y x) :
    wishes self self ownBeatitude ∧ prior commonGood ownBeatitude ∧
      ¬ prior ownBeatitude commonGood ∧ ownBeatitude ≠ commonGood := by
  have first := order _ _ participation
  have denied := Aquinas.CharityAndOrder.the_common_good_has_priority_even_for_a_participant_in_it
    groundedIn prior ownBeatitude commonGood participation order asymmetry
  refine ⟨wish, first, denied, ?_⟩
  intro equal
  subst commonGood
  exact denied first

end Aquinas.OnesShareInBeatitudeAndTheGoodLovedInFriendship
