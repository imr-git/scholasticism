import Scholasticism.Aquinas.SixDays

namespace Aquinas.TheOrderOfTheWorksAndTheUnityOfTheDay

/-- I.74 prologue, I.74.1–2. The pairing of three regions with the works that furnish them and the question whether the days are one have different answers to establish. Keep the correspondences in the text fixed. On Augustine’s interpretation distinct objects have an order even when they are known together. -/
theorem the_correspondence_of_the_six_works_does_not_decide_whether_angelic_knowing_is_successive {Region Work : Type}
    (heavens waters land : Region)
    (light plants : Work)
    (distinguished furnished : Region → Nat)
    (matching : Nat → Nat)
    (knownIn rank : Work → Nat)
    (oneDay : Nat)
    (pairing : ∀ r, matching (distinguished r) = furnished r)
    (d1 : distinguished heavens = 1)
    (d2 : distinguished waters = 2)
    (d3 : distinguished land = 3)
    (f4 : furnished heavens = 4)
    (f5 : furnished waters = 5)
    (f6 : furnished land = 6)
    (c1 : knownIn light = oneDay)
    (c2 : knownIn plants = oneDay)
    (order : rank light ≠ rank plants) :
    (matching 1 = 4 ∧ matching 2 = 5 ∧ matching 3 = 6) ∧ ((knownIn light = knownIn plants ∧ light ≠ plants) ∧ ¬ (∀ a b, knownIn a = knownIn b → rank a = rank b)) := by
  have pairs := Aquinas.Prima.three_regions_pair_the_works_of_distinction_and_adornment Region Nat heavens waters land 1 2 3 4 5 6 distinguished furnished matching pairing d1 d2 d3 f4 f5 f6
  have day := Aquinas.Prima.distinct_works_can_be_known_in_one_angelic_day Work Nat light plants oneDay knownIn rank c1 c2 order
  exact ⟨pairs,day,fun rule => order (rule _ _ day.1)⟩

end Aquinas.TheOrderOfTheWorksAndTheUnityOfTheDay
