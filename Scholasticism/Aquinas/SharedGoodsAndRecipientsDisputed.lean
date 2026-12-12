import Scholasticism.Aquinas.StagesAndLossOfCharityDisputed
import Scholasticism.Aquinas.CharityAndItsObjects

namespace Aquinas.SharedGoodsAndRecipientsDisputed

/-- II-II.25.1, arg. 1. The objection combines the precept of fear and love in Deuteronomy 10 with the distinction between human and divine fear. -/
theorem different_kinds_of_fear_transfer_to_love_only_if_their_object_distinctions_are_parallel
    {P K : Type}
    (fearKind loveKind : P → K)
    (god neighbor : P)
    (priorDistinction : fearKind god ≠ fearKind neighbor)
    (parallel : ∀ p q, loveKind p = loveKind q → fearKind p = fearKind q) :
    loveKind god ≠ loveKind neighbor := fun h => priorDistinction (parallel god neighbor h)

/-- II-II.25.1, arg. 2. The objection transfers the difference between latria and dulia to love through Aristotle’s language of being loved as being honored. -/
theorem the_distinction_of_worship_and_honor_differentiates_love_only_if_its_kinds_follow_the_same_classification
    {P H K : Type}
    (honorDue : P → H)
    (loveKind : P → K)
    (god neighbor : P)
    (differentHonors : honorDue god ≠ honorDue neighbor)
    (identification : ∀ p q, loveKind p = loveKind q → honorDue p = honorDue q) :
    loveKind god ≠ loveKind neighbor := fun h => differentHonors (identification god neighbor h)

/-- II-II.25.1, arg. 3. The objection takes the gloss on Matthew about hope giving rise to charity together with Jeremiah’s warning about trusting in human beings. -/
theorem the_appeal_to_jeremiah_requires_transferring_the_principal_ground_of_hope_to_every_recipient_of_love
    {P : Type}
    (principalGroundOfHope charitablyLoved : P → Prop)
    (person : P)
    (jeremiahReading : ¬ principalGroundOfHope person)
    (transfer : ∀ p, charitablyLoved p → principalGroundOfHope p) :
    ¬ charitablyLoved person := fun h => jeremiahReading (transfer person h)

/-- II-II.25.1, s. c.. First John 4 supplies an explicit requirement concerning love of a brother for someone who loves God. -/
theorem the_command_of_first_john_extends_from_the_lover_of_god_to_the_love_of_a_brother
    {P : Type}
    (lovesGod obligatedToLoveBrother : P → Prop)
    (hearer : P)
    (divineLove : lovesGod hearer)
    (firstJohn : ∀ p, lovesGod p → obligatedToLoveBrother p) :
    obligatedToLoveBrother hearer := firstJohn hearer divineLove

/-- II-II.25.1, ad 1. The reply distinguishes loving someone for a private advantage from loving what is of God in that person. The latter admits the same kind under a common ground. -/
theorem a_neighbor_and_god_can_be_loved_under_one_formal_reason
    {A R K : Type}
    (reason : A → R)
    (kind : A → K)
    (divineLove neighborLove : A)
    (oneGround : reason neighborLove = reason divineLove)
    (specification : ∀ a b, reason a = reason b → kind a = kind b) :
    kind neighborLove = kind divineLove := Aquinas.CharityAndItsObjects.love_of_neighbor_can_have_the_same_formal_ground_as_love_of_god reason kind divineLove neighborLove oneGround specification

/-- II-II.25.1, ad 2. The reply distinguishes relation to the common good in love from testimony to each person’s particular excellence in honor. -/
theorem a_shared_good_can_ground_one_love_while_distinct_personal_excellences_ground_distinct_honors
    {P G H : Type}
    (commonGood : P → G)
    (honorDue : P → H)
    (first second : P)
    (shared : commonGood first = commonGood second)
    (distinctHonors : honorDue first ≠ honorDue second) :
    ¬ (∀ p q, commonGood p = commonGood q → honorDue p = honorDue q) := fun h => distinctHonors (h first second shared)

/-- II-II.25.1, ad 3. Aquinas reuses the distinction about hoping in a human being from II–II.17.4 and applies the ordering by an end to loving one’s neighbor for God. -/
theorem the_earlier_distinction_between_a_principal_end_and_a_subordinate_helper_limits_the_warning_from_jeremiah
    {G H : Type}
    (assistsIn : H → G → Prop)
    (orderedTo : G → G → Prop)
    (helper : H)
    (service ultimateGood : G)
    (humanAid : assistsIn helper service)
    (subordination : orderedTo service ultimateGood) :
    ∃ g, assistsIn helper g ∧ orderedTo g ultimateGood := Aquinas.HopeAndItsObject.a_secondary_helper_can_serve_the_same_ultimate_good assistsIn orderedTo helper service ultimateGood humanAid subordination

/-- II-II.25.2, arg. 1. The objection points out that charity, considered as a habit, is neither God nor neighbor in the sense of the two recipients in Matthew 22. -/
theorem the_two_commandments_exclude_charity_as_an_object_only_if_every_loved_object_must_itself_be_god_or_neighbor
    {O : Type}
    (loved isGod isNeighbor : O → Prop)
    (charity : O)
    (twoRecipients : ∀ x, loved x → isGod x ∨ isNeighbor x)
    (distinct : ¬ isGod charity ∧ ¬ isNeighbor charity) :
    ¬ loved charity := fun h => (twoRecipients charity h).elim distinct.1 distinct.2

/-- II-II.25.2, arg. 2. The objection argues that charity itself cannot be a participant in beatitude and takes this to exclude its being loved. -/
theorem the_participation_test_applies_to_charity_as_a_recipient_only_if_everything_loved_must_receive_beatitude
    {O : Type}
    (charitablyLoved receivesBeatitude : O → Prop)
    (habit : O)
    (recipientRestriction : ∀ x, charitablyLoved x → receivesBeatitude x)
    (habitAsRecipient : ¬ receivesBeatitude habit) :
    ¬ charitablyLoved habit := fun h => habitAsRecipient (recipientRestriction habit h)

/-- II-II.25.2, arg. 3. The objection invokes the reciprocity condition to exclude the habit of charity as a friend capable of returning love. -/
theorem an_accident_cannot_be_a_reciprocating_friend_under_the_condition_in_the_ethics
    {O : Type}
    (isFriend returnsLove : O → Prop)
    (charity : O)
    (accident : ¬ returnsLove charity)
    (aristotle : ∀ x, isFriend x → returnsLove x) :
    ¬ isFriend charity := fun h => accident (aristotle charity h)

/-- II-II.25.2, s. c.. The cited description in De Trinitate moves from charitable love of the neighbor to love of the love itself. -/
theorem augustines_reflection_on_neighbor_love_identifies_a_further_good_that_the_lover_loves
    {P O : Type}
    (loves : P → O → Prop)
    (person : P)
    (neighbor charity : O)
    (neighborLove : loves person neighbor)
    (augustine : ∀ p, loves p neighbor → loves p charity) :
    loves person neighbor ∧ loves person charity := ⟨neighborLove, augustine person neighborLove⟩

/-- II-II.25.2, ad 1. Aquinas includes willing that the neighbor love God within love for the neighbor. An object willed for a person need not be a new recipient of friendship. -/
theorem loving_a_friends_good_does_not_add_a_third_person_to_the_twofold_command
    {P G : Type}
    (friends : P → Prop)
    (wishedFor : P → G → Prop)
    (person : P)
    (charity : G)
    (recipient : friends person)
    (gift : wishedFor person charity) :
    ∃ p, friends p ∧ wishedFor p charity := ⟨person, recipient, gift⟩

/-- II-II.25.2, ad 2. The reply identifies charity with the communication of spiritual life one wishes for a friend. -/
theorem charity_as_a_good_willed_for_the_friend_is_lovable_in_that_distinct_role
    {P G : Type}
    (friend : P → Prop)
    (willsFor lovedGood : P → G → Prop)
    (person : P)
    (charity : G)
    (friendship : friend person)
    (gift : willsFor person charity)
    (loveOfBenefit : ∀ p g, friend p → willsFor p g → lovedGood p g) :
    lovedGood person charity := Aquinas.CharityAndItsObjects.charity_can_be_a_good_one_wills_for_a_friend friend willsFor lovedGood person charity friendship gift loveOfBenefit

/-- II-II.25.2, ad 3. The reply restricts the preceding inference from absence of reciprocation to the friend personally considered. -/
theorem the_reciprocity_objection_is_valid_for_friends_as_recipients_and_leaves_open_goods_wished_for_them
    {O : Type}
    (recipient returnsLove goodForFriend : O → Prop)
    (charity : O)
    (reciprocity : ∀ x, recipient x → returnsLove x)
    (habit : ¬ returnsLove charity)
    (desiredGift : goodForFriend charity) :
    goodForFriend charity ∧ ¬ recipient charity := ⟨desiredGift, fun h => habit (reciprocity charity h)⟩

/-- II-II.25.3, arg. 1. Wisdom 11 describes divine love for what exists. The objection invokes human conformity to God in charity. -/
theorem the_argument_from_wisdom_transfers_divine_love_of_creatures_to_human_charity_under_a_principle_of_imitation
    {C : Type}
    (existsAsCreature belovedOfGod toBeLovedByHumans : C → Prop)
    (creature : C)
    (created : existsAsCreature creature)
    (wisdom : ∀ c, existsAsCreature c → belovedOfGod c)
    (imitation : ∀ c, belovedOfGod c → toBeLovedByHumans c) :
    toBeLovedByHumans creature := imitation creature (wisdom creature created)

/-- II-II.25.3, arg. 2. The objector compares the vestige in an irrational creature with the image in a rational one. -/
theorem a_divine_vestige_qualifies_a_creature_as_a_friend_only_if_every_likeness_confers_the_same_capacity
    {C : Type}
    (bearsVestige resemblesGod canShareBeatitude : C → Prop)
    (creature : C)
    (trace : bearsVestige creature)
    (likeness : ∀ c, bearsVestige c → resemblesGod c)
    (transfer : ∀ c, resemblesGod c → canShareBeatitude c) :
    canShareBeatitude creature := transfer creature (likeness creature trace)

/-- II-II.25.3, arg. 3. The objection compares faith in the creation narratives about animals and plants with loving creatures in friendship. -/
theorem the_faith_analogy_requires_transferring_the_range_of_truth_claims_to_the_range_of_friends
    {C : Type}
    (subjectOfRevealedTruth friendInCharity : C → Prop)
    (creature : C)
    (creationArticle : subjectOfRevealedTruth creature)
    (parallel : ∀ c, subjectOfRevealedTruth c → friendInCharity c) :
    friendInCharity creature := parallel creature creationArticle

/-- II-II.25.3, s. c.. The argument restricts friendship to the neighbor who shares rational life and excludes an irrational creature in that capacity. -/
theorem the_restriction_to_neighbors_excludes_an_irrational_creature_as_a_fellow_participant_on_the_articles_premise
    {C : Type}
    (rationalLife neighbor friendInCharity : C → Prop)
    (creature : C)
    (condition : ¬ rationalLife creature)
    (neighborSense : ∀ c, neighbor c → rationalLife c)
    (friendship : ∀ c, friendInCharity c → neighbor c) :
    ¬ friendInCharity creature := fun h => condition (neighborSense creature (friendship creature h))

/-- II-II.25.3, ad 1. The short reply points to the respondeo, which allows willing a creature’s continued being for God’s honor or a neighbor’s use. -/
theorem loving_the_preservation_of_a_creature_can_be_distinguished_from_its_being_a_direct_recipient_of_friendship
    {C : Type}
    (preservedForDivineHonor friendInBeatitude : C → Prop)
    (creature : C)
    (preservation : preservedForDivineHonor creature)
    (noSharedLife : ¬ friendInBeatitude creature) :
    ¬ (∀ c, preservedForDivineHonor c → friendInBeatitude c) := fun h => noSharedLife (h creature preservation)

/-- II-II.25.3, ad 2. The reply distinguishes likeness by vestige from likeness by image in the respect required for participation in beatitude. -/
theorem the_vestige_of_god_in_a_creature_does_not_entail_its_capacity_for_eternal_life
    {C : Type}
    (divineVestige capacityForGlory : C → Prop)
    (creature : C)
    (likeness : divineVestige creature)
    (limitation : ¬ capacityForGlory creature) :
    ¬ (∀ c, divineVestige c → capacityForGlory c) := fun h => limitation (h creature likeness)

/-- II-II.25.3, ad 3. The reply compares the scope of truths believed with the scope of friendship in a common beatitude. Truth about the creature is retained in the same model. -/
theorem truth_about_a_creature_is_compatible_with_the_creatures_lacking_the_good_shared_by_friends_in_charity
    {P G : Type} (wishes : P → P → Prop) (shares : P → G → Prop)
    (subjectOfTruth : P → Prop) (human creature : P) (beatitude : G)
    (faith : subjectOfTruth creature) (limit : ¬ shares creature beatitude) :
    subjectOfTruth creature ∧
      ¬ Aquinas.CharityAsFriendship.FriendsThrough wishes shares beatitude human creature :=
  ⟨faith, Aquinas.CharityAndItsObjects.lack_of_participation_blocks_friendship_in_beatitude
    wishes shares human creature beatitude limit⟩

/-- II-II.25.4, arg. 1. The objection reads Gregory’s comment about the minimum of two persons as applying to every charitable love. -/
theorem gregorys_minimum_of_two_excludes_a_reflexive_relation_only_when_love_is_taken_as_interpersonal_friendship
    {P : Type}
    (charitableRelation : P → P → Prop)
    (person : P)
    (twoPersons : ∀ x y, charitableRelation x y → x ≠ y) :
    ¬ charitableRelation person person := fun h => twoPersons person person h rfl

/-- II-II.25.4, arg. 2. The objection takes reciprocity and equality in Aristotle’s account to concern distinct persons standing in relation to each other. -/
theorem the_condition_of_distinct_reciprocating_persons_rules_out_self_friendship_in_that_restricted_sense
    {P : Type}
    (friendship : P → P → Prop)
    (self : P)
    (relationalRequirement : ∀ x y, friendship x y → x ≠ y) :
    ¬ friendship self self := fun h => relationalRequirement self self h rfl

/-- II-II.25.4, arg. 3. Paul censures self-lovers in Second Timothy 3. The objector treats every form of loving oneself as falling under the censured use. -/
theorem the_condemnation_of_self_love_in_second_timothy_requires_an_unrestricted_reading_to_exclude_all_self_love
    {P : Type}
    (lovesSelf censured charitableSelfLove : P → Prop)
    (paulReading : ∀ p, lovesSelf p → censured p)
    (faultless : ∀ p, charitableSelfLove p → ¬ censured p)
    (scope : ∀ p, charitableSelfLove p → lovesSelf p) :
    ∀ p, ¬ charitableSelfLove p := fun p h => faultless p h (paulReading p (scope p h))

/-- II-II.25.4, s. c.. Leviticus 19 instructs love of neighbor as of oneself. The sed contra treats rightful self-love as the measure in that comparison. -/
theorem the_self_comparison_in_leviticus_can_place_ones_own_good_under_the_charitable_standard
    {P : Type}
    (requiredNeighborLove requiredSelfLove : P → Prop)
    (hearer : P)
    (leviticus : requiredNeighborLove hearer)
    (comparison : ∀ p, requiredNeighborLove p → requiredSelfLove p) :
    requiredSelfLove hearer := comparison hearer leviticus

/-- II-II.25.4, ad 1. The reply restricts Gregory to the common account of interpersonal friendship. Loving oneself for God need not be an instance with two distinct friends. -/
theorem gregorys_two_person_description_can_be_preserved_while_a_person_loves_their_own_good
    {P : Type}
    (lovesOwnGood : P → Prop)
    (pairedFriends : P → P → Prop)
    (person : P)
    (selfConcern : lovesOwnGood person)
    (distinctFriends : ∀ p q, pairedFriends p q → p ≠ q) :
    lovesOwnGood person ∧ ¬ pairedFriends person person := ⟨selfConcern, fun h => distinctFriends person person h rfl⟩

/-- II-II.25.4, ad 2. Aquinas explicitly applies the previous response to the second objection. The distinction between self-concern and a relation between two friends is reused. -/
theorem the_second_objection_shares_the_first_replies_restriction_to_interpersonal_friendship
    {P : Type}
    (lovesOwnGood : P → Prop)
    (pairedFriends : P → P → Prop)
    (person : P)
    (selfConcern : lovesOwnGood person)
    (distinctFriends : ∀ p q, pairedFriends p q → p ≠ q) :
    lovesOwnGood person ∧ ¬ pairedFriends person person := gregorys_two_person_description_can_be_preserved_while_a_person_loves_their_own_good lovesOwnGood pairedFriends person selfConcern distinctFriends

/-- II-II.25.4, ad 3. Aquinas distinguishes following sensible inclination as ruling principle from pursuing what is good for one’s rational nature. -/
theorem censure_of_self_indulgence_does_not_exclude_willing_ones_rational_good
    {P : Type}
    (willsRationalGood followsSenseAsRuler : P → Prop)
    (person : P)
    (selfLove : willsRationalGood person)
    (order : ¬ followsSenseAsRuler person) :
    ¬ (∀ p, willsRationalGood p → followsSenseAsRuler p) := fun h => order (h person selfLove)

end Aquinas.SharedGoodsAndRecipientsDisputed
