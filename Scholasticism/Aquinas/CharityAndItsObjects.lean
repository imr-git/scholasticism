import Scholasticism.Aquinas.CharityAndGrowth

namespace Aquinas.CharityAndItsObjects

/-- II-II.25.1, co.. Love specified by its reason can have one kind across different recipients when God supplies the reason for both acts. -/
theorem love_of_neighbor_can_have_the_same_formal_ground_as_love_of_god
    {A R K : Type}
    (reason : A → R)
    (kind : A → K)
    (divineLove neighborLove : A)
    (oneGround : reason neighborLove = reason divineLove)
    (specification : ∀ a b, reason a = reason b → kind a = kind b) :
    kind neighborLove = kind divineLove := specification neighborLove divineLove oneGround

/-- II-II.25.2, co.. Love of the virtue itself is intelligible through the good one desires a friend to have. -/
theorem charity_can_be_a_good_one_wills_for_a_friend
    {A G : Type}
    (friend : A → Prop)
    (willsGood cherishesForFriend : A → G → Prop)
    (person : A)
    (charity : G)
    (friendship : friend person)
    (gift : willsGood person charity)
    (loveOfBenefit : ∀ a g, friend a → willsGood a g → cherishesForFriend a g) :
    cherishesForFriend person charity := loveOfBenefit person charity friendship gift

/-- II-II.25.3, co. The failure of a proposed friend to share the relevant common life rules out friendship in that good even where the creature is cherished for another’s sake. -/
theorem lack_of_participation_blocks_friendship_in_beatitude
    {P G : Type} (wishes : P → P → Prop) (shares : P → G → Prop)
    (person creature : P) (beatitude : G) (cannotShare : ¬ shares creature beatitude) :
    ¬ CharityAsFriendship.FriendsThrough wishes shares beatitude person creature :=
  fun friendship => cannotShare friendship.2.2.2

/-- II-II.25.4, co.. The rule of loving what belongs to God also applies to the very person who loves. -/
theorem belonging_to_the_beloved_extends_charity_to_oneself
    {P : Type}
    (belongsToGod : P → Prop)
    (loves : P → P → Prop)
    (person : P)
    (belonging : belongsToGod person)
    (extension : ∀ p, belongsToGod p → loves person p) :
    ∃ p, loves p p := ⟨person, extension person belonging⟩

/-- II-II.25.5, co.. Charity can value a body created for good while willing the removal of the corruption that impedes its use. -/
theorem loving_the_body_can_include_willing_its_healing
    {B : Type}
    (createdForGood obstructed seeksHealing lovesCreatedBody : B → Prop)
    (body : B)
    (creation : createdForGood body)
    (injury : obstructed body)
    (love : ∀ b, createdForGood b → lovesCreatedBody b)
    (care : ∀ b, lovesCreatedBody b → obstructed b → seeksHealing b) :
    lovesCreatedBody body ∧ seeksHealing body := ⟨love body creation, care body (love body creation) injury⟩

/-- II-II.25.6, co.. Willing someone the good of beatitude can be combined with opposing the fault that obstructs that good. -/
theorem a_persons_capacity_for_beatitude_and_the_fault_have_distinct_objects
    {P F : Type}
    (capable willsBeatitude : P → Prop)
    (impedes opposes : F → P → Prop)
    (person : P)
    (fault : F)
    (nature : capable person)
    (injury : impedes fault person)
    (love : ∀ p, capable p → willsBeatitude p)
    (remedy : ∀ f p, impedes f p → willsBeatitude p → opposes f p) :
    willsBeatitude person ∧ opposes fault person := ⟨love person nature, remedy fault person injury (love person nature)⟩

/-- II-II.25.7, co.. Someone pursuing apparent self-interest can damage the inward good that genuine friendship with oneself would preserve. -/
theorem misidentifying_ones_chief_good_can_undermine_true_self_love
    {P : Type}
    (seeksApparentGood damagesInnerGood rightlyLovesSelf : P → Prop)
    (person : P)
    (pursuit : seeksApparentGood person)
    (damage : damagesInnerGood person)
    (friendship : ∀ p, rightlyLovesSelf p → ¬ damagesInnerGood p) :
    seeksApparentGood person ∧ ¬ rightlyLovesSelf person := ⟨pursuit, fun h => friendship person h damage⟩

/-- II-II.25.8, co.. Enmity between persons leaves the enemy within a universal orientation of charity toward neighbors. -/
theorem an_enemy_still_falls_under_general_neighbor_love
    {P : Type}
    (neighbor enemy lovesUnderGeneralCharity : P → Prop)
    (person : P)
    (hostility : enemy person)
    (humanNeighbor : neighbor person)
    (extension : ∀ p, neighbor p → lovesUnderGeneralCharity p) :
    ∃ p, enemy p ∧ lovesUnderGeneralCharity p := ⟨person, hostility, extension person humanNeighbor⟩

/-- II-II.25.9, co.. A public benefit offered to every neighbor meeting a condition also reaches an enemy who meets the condition. -/
theorem common_benefits_must_reach_an_enemy_when_the_general_rule_applies
    {P : Type}
    (eligible enemy receivesCommonBenefit : P → Prop)
    (person : P)
    (need : eligible person)
    (hostility : enemy person)
    (generalProvision : ∀ p, eligible p → receivesCommonBenefit p) :
    enemy person ∧ receivesCommonBenefit person := ⟨hostility, generalProvision person need⟩

/-- II-II.25.10, co. Aquinas interprets the comparison with angels in Matthew 22 as licensing a shared final good for human and angelic friends. -/
theorem a_shared_beatitude_allows_friendship_with_angels
    {P G : Type} (wishes : P → P → Prop) (shares : P → G → Prop)
    (human angel : P) (beatitude : G)
    (reciprocity : wishes human angel ∧ wishes angel human)
    (humanEnd : shares human beatitude) (angelicEnd : shares angel beatitude) :
    CharityAsFriendship.FriendsThrough wishes shares beatitude human angel :=
  ⟨reciprocity.1, reciprocity.2, humanEnd, angelicEnd⟩

/-- II-II.25.11, co. The argument about demons distinguishes the created nature one can wish preserved from participation in the beatitude on which friendship is founded. -/
theorem preserving_a_created_nature_does_not_require_friendship_in_glory
    {P G : Type} (wishes : P → P → Prop) (shares : P → G → Prop)
    (human spirit : P) (beatitude : G) (willsPreservation : P → Prop)
    (nature : willsPreservation spirit) (excluded : ¬ shares spirit beatitude) :
    willsPreservation spirit ∧
      ¬ CharityAsFriendship.FriendsThrough wishes shares beatitude human spirit :=
  ⟨nature, lack_of_participation_blocks_friendship_in_beatitude
    wishes shares human spirit beatitude excluded⟩

/-- II-II.25.12, co.. Being the source of beatitude and participating in it are reasons for love that can be distinguished even when source and participant are loved by one habit. -/
theorem distinct_relations_to_beatitude_distinguish_the_objects_of_charity
    {P : Type}
    (source participant : P → Prop)
    (god neighbor : P)
    (cause : source god)
    (sharedGood : participant neighbor)
    (dependent : ¬ source neighbor) :
    god ≠ neighbor ∧ participant neighbor := ⟨fun h => dependent (h ▸ cause), sharedGood⟩

end Aquinas.CharityAndItsObjects
