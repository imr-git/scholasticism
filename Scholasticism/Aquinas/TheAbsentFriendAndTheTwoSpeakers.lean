import Scholasticism.Aquinas.MoralLoveEffects

namespace Aquinas.TheAbsentFriendAndTheTwoSpeakers

/-- I-II.28.1 arg. 1, co., ad 1. Love can move a separated person to
seek another. The pleasure at issue is pleasure in actual company. -/
theorem love_of_the_absent_friend_can_seek_company_before_delight_in_company_is_possible
    {P : Type} (p q : P) (loves bond away wants seeks enjoys : P → P → Prop)
    (love : loves p q) (apart : away p q)
    (affection : ∀ x y, loves x y → bond x y)
    (desire : ∀ x y, bond x y → away x y → wants x y)
    (motion : ∀ x y, wants x y → seeks x y)
    (delight : ∀ x y, enjoys x y → ¬ away x y) :
    bond p q ∧ wants p q ∧ seeks p q ∧ ¬ enjoys p q := by
  obtain ⟨united, pursuit⟩ := Aquinas.MoralLoveEffects.affective_union_and_sought_presence
    loves bond away wants seeks p q love apart affection desire motion
  exact ⟨united, desire p q united apart, pursuit, fun h => delight p q h apart⟩

/-- I-II.28.1 arg. 2, ad 2. A common form can already be present in
separated people before they are able to live in each other's company. -/
theorem friends_can_share_a_form_and_have_a_ground_for_goodwill_before_they_live_together
    {P F : Type} (p q : P) (f : F) (has : P → F → Prop)
    (similar goodwill company : P → P → Prop)
    (share : has p f ∧ has q f)
    (basis : ∀ x y z, has x z → has y z → similar x y)
    (inclines : ∀ x y, similar x y → goodwill x y) (apart : ¬ company p q) :
    similar p q ∧ goodwill p q ∧ ¬ (∀ x y, similar x y → company x y) := by
  have likeness := basis p q f share.1 share.2
  have disposed := Aquinas.MoralLoveCauses.common_form_disposes_to_benevolence
    has similar goodwill p q f share basis inclines
  exact ⟨likeness, disposed, fun universal => apart (universal p q likeness)⟩

/-- I-II.28.1 ad 2. An activity that preserves two distinct speakers
cannot fuse them into a single resulting participant. Numerical survival
is represented by a return map that recovers each original speaker. -/
theorem the_conversation_of_two_friends_cannot_preserve_both_speakers_as_one_individual
    {P R : Type} (p q : P) (distinct : p ≠ q) (after : P → R) (who : R → P) :
    ((who (after p) = p ∧ who (after q) = q) → after p ≠ after q) ∧
    (after p = after q → who (after p) ≠ p ∨ who (after q) ≠ q) := by
  have preserve := fun (first : who (after p) = p) (second : who (after q) = q)
    (one : after p = after q) => distinct (first.symm.trans ((congrArg who one).trans second))
  constructor
  · exact fun both => preserve both.1 both.2
  · intro one
    by_cases first : who (after p) = p
    · exact Or.inr (fun second => preserve first second one)
    · exact Or.inl first

/-- I-II.28.1 arg. 3, ad 3. The knower may possess the likeness of a
person while the lover seeks that very person. The difference can be
tested with two people sharing the same represented feature. -/
theorem one_likeness_shared_by_two_people_need_not_identify_the_person_whose_company_is_sought
    {P F : Type} (friend other : P) (imageOf : P → F) (image : F)
    (first : imageOf friend = image) (second : imageOf other = image)
    (seeksCompany : P → Prop) (seeks : seeksCompany friend) (doesNot : ¬ seeksCompany other) :
    imageOf friend = imageOf other ∧ friend ≠ other ∧
    ¬ (∀ p, imageOf p = image → seeksCompany p) := by
  exact ⟨first.trans second.symm, fun same => doesNot (same ▸ seeks),
    fun all => doesNot (all other second)⟩

/-- I-II.28.1 co. The good of a friend can become the lover's concern
even when he seeks the good exclusively for that friend. This uses
I-II.26.4's distinction between good and beneficiary. -/
theorem to_will_a_good_exclusively_for_a_friend_preserves_both_objects_of_the_act
    {P G : Type} (lover friend : P) (gift : G) (will : P → G → P → Prop)
    (lovedGood : P → G → Prop) (lovedFriend : P → P → Prop)
    (wish : will lover gift friend) (exclusively : ∀ q, will lover gift q → q = friend)
    (distinct : lover ≠ friend) (good : ∀ p g q, will p g q → lovedGood p g)
    (beneficiary : ∀ p g q, will p g q → lovedFriend p q) :
    (lovedGood lover gift ∧ lovedFriend lover friend) ∧ ¬ will lover gift lover := by
  have both := Aquinas.MoralLove.willing_good_for_another_has_two_terms
    will lovedGood lovedFriend lover friend gift wish good beneficiary
  exact ⟨both, fun own => distinct (exclusively lover own)⟩

end Aquinas.TheAbsentFriendAndTheTwoSpeakers
