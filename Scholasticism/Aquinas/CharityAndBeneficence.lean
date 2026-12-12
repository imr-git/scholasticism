import Scholasticism.Aquinas.CharityAndMercy

namespace Aquinas.CharityAndBeneficence

/-- II-II.31.1, co.. When an agent can execute the good intended for a friend, an act of beneficence expresses antecedent goodwill. -/
theorem doing_the_good_one_wills_carries_goodwill_into_effect
    {P G : Type}
    (wishes effects : P → G → Prop)
    (canDo : P → G → Prop)
    (friend : P)
    (good : G)
    (intention : wishes friend good)
    (means : canDo friend good)
    (execution : ∀ p g, wishes p g → canDo p g → effects p g) :
    wishes friend good ∧ effects friend good := ⟨intention, execution friend good intention means⟩

/-- II-II.31.2, co.. All people may be included in goodwill without an agent having the opportunity to do good to every person at once. -/
theorem general_beneficence_is_exercised_under_concrete_opportunities
    {P : Type}
    (goodwill opportunity assisted : P → Prop)
    (distant : P)
    (rangeOfLove : ∀ p, goodwill p)
    (circumstances : ¬ opportunity distant)
    (feasibility : ∀ p, assisted p → opportunity p) :
    goodwill distant ∧ ¬ assisted distant := ⟨rangeOfLove distant, fun h => circumstances (feasibility distant h)⟩

/-- II-II.31.3, co.. A stranger’s extreme need and a relative’s lesser need supply a case in which kinship alone fails to determine whom one should assist first. -/
theorem extreme_need_can_override_the_usual_priority_of_kinship
    {P : Type}
    (closer helpedFirst : P → P → Prop)
    (relative stranger : P)
    (kinship : closer relative stranger)
    (urgency : helpedFirst stranger relative)
    (asymmetric : ∀ x y, helpedFirst x y → ¬ helpedFirst y x) :
    ¬ (∀ x y, closer x y → helpedFirst x y) := fun h => asymmetric stranger relative urgency (h relative stranger kinship)

/-- II-II.31.4, co.. Specifying habits through their formal objects explains why beneficence under the common aspect of good belongs to charity. -/
theorem the_general_good_of_a_friend_is_one_formal_object_for_love_and_beneficence
    {A G K : Type}
    (formalGood : A → G)
    (habitKind : A → K)
    (willing doing : A)
    (friendGood : formalGood willing = formalGood doing)
    (distinction : ∀ x y, formalGood x = formalGood y → habitKind x = habitKind y) :
    habitKind willing = habitKind doing := distinction willing doing friendGood

end Aquinas.CharityAndBeneficence
