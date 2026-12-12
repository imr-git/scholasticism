import Scholasticism.Aquinas.FriendshipAndParticipationDisputed
namespace Aquinas.ThePowerThatDoesNotSeparateAndTheVirtueOfCharity

/-- II-II.23.3, s.c., 39742. Augustine explains why power cannot separate someone from charity. In the moral reading the upright affection in us unites, while in another person it favors union. The scholastic citation instead identifies charity itself as the uniting virtue. -/
theorem the_power_that_cannot_separate_from_charity_and_the_affection_that_unites_to_god_have_distinct_roles_in_romans {Reading : Type}
    (r powerCase love : Reading)
    (worldly otherVirtue ownVirtue overcomes helps joins separates charity upright : Reading → Prop)
    (interpretations : ∀ x, worldly x ∨ otherVirtue x ∨ ownVirtue x)
    (inferior : ∀ x, worldly x → ¬ overcomes x)
    (wouldPrevail : ∀ x, worldly x → separates x → overcomes x)
    (supports : ∀ x, otherVirtue x → helps x)
    (unites : ∀ x, ownVirtue x → joins x)
    (helpful : ∀ x, helps x → ¬ separates x)
    (uniting : ∀ x, joins x → ¬ separates x)
    (worldlyCase : worldly powerCase ∧ ¬ charity powerCase)
    (givenLove : charity love)
    (scholastic : ∀ x, charity x → upright x ∧ joins x) :
    (¬ separates r ∧ (otherVirtue r → helps r) ∧ (ownVirtue r → joins r)) ∧ ¬ (∀ x, ¬ separates x → charity x) ∧ (∃ x, upright x ∧ joins x) := by
  have source := fun x => Lombard.a_worldly_power_and_an_upright_disposition_fail_to_separate_from_god_on_different_grounds_in_augustines_reading_of_romans x worldly otherVirtue ownVirtue overcomes helps joins separates (interpretations x) (inferior x) (wouldPrevail x) (supports x) (unites x) (helpful x) (uniting x)
  have witness := Aquinas.FriendshipAndParticipationDisputed.augustine_attributes_the_union_with_god_to_a_right_affection_of_love charity upright joins love givenLove scholastic
  exact ⟨source r,fun rule => worldlyCase.2 (rule _ ((source powerCase).1)),witness⟩

/-- II-II.23.3, co., 39743. From the scholastic testimony that charity unites to God, the actual answer infers that it attains the divine measure of good action. Non-separation alone would not give that classification. -/
theorem the_affection_that_unites_to_god_reaches_the_divine_rule_under_the_premise_supplied_in_the_answer {Quality : Type}
    (love : Quality)
    (charity joins upright reaches goodOperation : Quality → Prop)
    (present : charity love)
    (testimony : ∀ q, charity q → upright q ∧ joins q)
    (measure : ∀ q, joins q → reaches q)
    (goodness : ∀ q, reaches q → goodOperation q) :
    upright love ∧ reaches love ∧ goodOperation love := by
  have affection := testimony _ present
  have operation := Aquinas.CharityAsFriendship.union_with_the_divine_rule_meets_the_measure_of_virtue joins reaches goodOperation love affection.2 measure goodness
  exact ⟨affection.1,measure _ affection.2,operation⟩

end Aquinas.ThePowerThatDoesNotSeparateAndTheVirtueOfCharity
