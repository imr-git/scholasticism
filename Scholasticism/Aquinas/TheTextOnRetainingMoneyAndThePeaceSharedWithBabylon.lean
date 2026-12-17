import Scholasticism.Aquinas.WealthAndHonor
import Scholasticism.Aquinas.TheSoulAndItsObject

namespace Aquinas.TheTextOnRetainingMoneyAndThePeaceSharedWithBabylon

/-- I–II.2.1 s.c. With one standard, the printed comparison distinguishes happiness and wealth. Under manuscript F the first preference concerns money too, so the two strict rankings would conflict unless their respects differ. -/
theorem substituting_money_for_beatitude_in_the_retention_premise_changes_the_comparison
    {Good : Type} (money happiness : Good) (keep give : Good → Nat)
    (possessing : give happiness < keep happiness) (liberality : keep money < give money) :
    money ≠ happiness ∧ ¬ give money < keep money ∧
    ∃ otherKeep otherGive : Good → Nat, otherGive money < otherKeep money ∧ keep money < give money := by
  have diff := Aquinas.WealthAndHonor.the_superiority_of_generous_distribution_distinguishes_wealth_from_happiness
    money happiness keep give possessing liberality
  exact ⟨diff, Nat.lt_asymm liberality, fun _ => 1, fun _ => 0, Nat.zero_lt_succ 0, liberality⟩

/-- I–II.2.1 s.c., Consolation II prose 5. Boethius compares the undivided reception of a voice by several hearers with a transfer of money that changes its possessor. -/
theorem one_voice_can_reach_two_hearers_whole_while_the_same_coin_cannot_be_the_exclusive_possession_of_both
    {Person Object : Type} (giver receiver : Person) (coin voice : Object)
    (ownsAfter hearsAll : Person → Object → Prop) (different : giver ≠ receiver)
    (transferred : ownsAfter receiver coin) (exclusive : ∀ p q, ownsAfter p coin → ownsAfter q coin → p = q)
    (hear : hearsAll giver voice ∧ hearsAll receiver voice) :
    ¬ ownsAfter giver coin ∧ hearsAll giver voice ∧ hearsAll receiver voice ∧
      ¬ (∀ p q, hearsAll p voice → hearsAll q voice → p = q) := by
  exact ⟨fun h => different (exclusive _ _ h transferred), hear.1, hear.2, fun all => different (all _ _ hear.1 hear.2)⟩

/-- I–II.2.8 s.c. Augustine, City of God XIX.26. The pilgrim people have a reason to seek the temporal peace of the city among whom they reside, although present use of peace is compatible with alienation from God. -/
theorem the_temporary_peace_shared_with_babylon_can_benefit_both_cities_without_settling_their_final_good
    {City Peace : Type} (pilgrims babylon : City) (civicPeace : Peace)
    (uses benefits : City → Peace → Prop) (turnedToGod blessed : City → Prop)
    (shared : uses pilgrims civicPeace ∧ uses babylon civicPeace) (good : ∀ c, uses c civicPeace → benefits c civicPeace)
    (alienated : ¬ turnedToGod babylon) (source : ∀ c, blessed c → turnedToGod c) :
    (benefits pilgrims civicPeace ∧ benefits babylon civicPeace) ∧ ¬ blessed babylon ∧
      ¬ (∀ c, benefits c civicPeace → blessed c) := by
  have both := And.intro (good _ shared.1) (good _ shared.2)
  have lacks : ¬ blessed babylon := fun h => alienated (source _ h)
  exact ⟨both, lacks, fun identifies => lacks (identifies _ both.2)⟩

end Aquinas.TheTextOnRetainingMoneyAndThePeaceSharedWithBabylon
