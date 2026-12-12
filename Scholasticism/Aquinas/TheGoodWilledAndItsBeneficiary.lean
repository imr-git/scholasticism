import Scholasticism.Aquinas.MoralLove

namespace Aquinas.TheGoodWilledAndItsBeneficiary

/-- I-II.26.4 co. The two termini occur in one willing. A case in
which a person seeks a good for herself still has both roles. -/
theorem willing_something_good_for_oneself_still_has_both_termini
    {Person Good : Type} (wills : Person → Good → Person → Prop)
    (asGood : Person → Good → Prop) (forWhom : Person → Person → Prop)
    (lover : Person) (gift : Good) (selfCare : wills lover gift lover)
    (object : ∀ p g q, wills p g q → asGood p g)
    (recipient : ∀ p g q, wills p g q → forWhom p q) :
    asGood lover gift ∧ forWhom lover lover ∧ ∃ g, wills lover g lover := by
  have both := Aquinas.MoralLove.willing_good_for_another_has_two_terms wills asGood forWhom
    lover lover gift selfCare object recipient
  exact ⟨both.1, both.2, gift, selfCare⟩

/-- I-II.26.4 arg. 1–2 and ad 1. A lover can wish a friend a good that
is already present. The two intentional roles can occur without an
established friendship and without the passion of desire for an absent good. -/
theorem both_roles_of_love_can_be_present_without_a_settled_habit_or_desire_for_an_absent_good
    {Person Good : Type} (giver friend : Person) (health : Good)
    (wills : Person → Good → Person → Prop) (friendship : Person → Person → Prop)
    (present desiredAsAbsent : Good → Prop)
    (wish : wills giver health friend) (new : ¬ friendship giver friend)
    (enjoyed : present health) (lack : ∀ g, desiredAsAbsent g → ¬ present g) :
    (∃ g, wills giver g friend) ∧ (∃ p, wills giver health p) ∧
    ¬ friendship giver friend ∧ ¬ desiredAsAbsent health := by
  exact ⟨⟨health, wish⟩, ⟨friend, wish⟩, new, fun h => lack health h enjoyed⟩

/-- I-II.26.4 s.c. Sweetness explains the drinker's desire. The desire
can fail for dry wine, and neither wine can return goodwill. -/
theorem sweet_and_dry_wine_distinguish_the_reason_for_desire_from_friendship
    {Thing : Type} (sweetWine dryWine : Thing) (sweet desired reciprocates friend : Thing → Prop)
    (first : sweet sweetWine) (second : ¬ sweet dryWine)
    (taste : ∀ x, desired x ↔ sweet x) (lifeless : ¬ reciprocates sweetWine)
    (reciprocity : ∀ x, friend x → reciprocates x) :
    (desired sweetWine ∧ ¬ desired dryWine) ∧
    (¬ friend sweetWine ∧ ¬ (∀ x, desired x → friend x)) := by
  have wants := (taste sweetWine).mpr first
  have noFriend := fun h => lifeless (reciprocity sweetWine h)
  exact ⟨⟨wants, fun h => second ((taste dryWine).mp h)⟩, noFriend, fun all => noFriend (all _ wants)⟩

/-- I-II.26.4 co. Within this willing, replace the benefit by a second
one serving the same friend. The relation to the beneficiary survives.
A benefit presented only as good for that friend inherits its rationale
from this relation. Nothing here denies its other grounds of goodness. -/
theorem a_change_of_benefit_can_preserve_the_beneficiary_and_the_ground_of_willing
    {Person Good : Type} (friend : Person) (first next : Good) (different : first ≠ next)
    (willsFor : Good → Person → Prop) (beneficiary : Person → Prop)
    (asGoodFor : Good → Person → Prop)
    (wishes : willsFor first friend ∧ willsFor next friend)
    (roles : ∀ g p, willsFor g p → beneficiary p ∧ asGoodFor g p) :
    beneficiary friend ∧ ∃ g h, g ≠ h ∧ asGoodFor g friend ∧ asGoodFor h friend := by
  have one := roles first friend wishes.1
  have two := roles next friend wishes.2
  exact ⟨one.1, first, next, different, one.2, two.2⟩

/-- I-II.26.4 arg. 3, ad 3. Self-interest enters as the further end to
which the friend's good is subordinated. Merely receiving pleasure
from a friend's good would not meet that premise. -/
theorem wishing_a_friend_some_good_can_coexist_with_subordination_to_ones_own_advantage
    {Tie : Type} (useful : Tie) (wishesFriendGood ownFurtherEnd perfect : Tie → Prop)
    (wish : wishesFriendGood useful) (subordinate : ownFurtherEnd useful)
    (forSelf : ∀ t, perfect t → ¬ ownFurtherEnd t) :
    (wishesFriendGood useful ∧ ¬ perfect useful) ∧
    ¬ (∀ t, wishesFriendGood t → perfect t) := by
  have imperfect := fun h => forSelf useful h subordinate
  exact ⟨⟨wish, imperfect⟩, fun all => imperfect (all useful wish)⟩

/-- I-II.26.4 co. The analogy is a transfer of an order of dependence:
the good possessed by a subject has priority over the good considered
precisely as another's. The latter judgment requires a bearer. -/
theorem the_good_considered_as_anothers_presupposes_a_bearer_of_goodness
    {Good Person : Type} (g : Good) (goodFor existsIn : Good → Person → Prop)
    (hasBeing hasGoodness : Person → Prop)
    (participation : ∀ x p, goodFor x p → existsIn x p)
    (dependence : ∀ x p, existsIn x p → hasBeing p)
    (conversion : ∀ p, hasBeing p ↔ hasGoodness p) :
    (∀ p, goodFor g p → hasGoodness p) ∧
    ((¬ ∃ p, hasGoodness p) → ¬ ∃ p, goodFor g p) := by
  have ground := fun p (h : goodFor g p) =>
    (conversion p).mp (dependence g p (participation g p h))
  exact ⟨ground, fun noBearer ⟨p, h⟩ => noBearer ⟨p, ground p h⟩⟩

end Aquinas.TheGoodWilledAndItsBeneficiary
