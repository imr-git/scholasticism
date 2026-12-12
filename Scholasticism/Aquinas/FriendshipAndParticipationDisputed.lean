import Scholasticism.Aquinas.PromiseAdmonitionAndDemonstrationDisputed
import Scholasticism.Aquinas.CharityAsFriendship
import Scholasticism.Lombard.IndwellingCharityArguments

namespace Aquinas.FriendshipAndParticipationDisputed

/-- II-II.23.1, arg. 1. The objection reads Daniel 2 alongside Aristotle’s association of friendship with living together and treats bodily association as necessary. -/
theorem the_objection_from_daniel_would_exclude_friendship_if_its_shared_life_had_to_be_bodily
    {P : Type}
    (bodilyCompany friendship : P → P → Prop)
    (human god : P)
    (danielReading : ¬ bodilyCompany human god)
    (bodilyRestriction : ∀ p q, friendship p q → bodilyCompany p q) :
    ¬ friendship human god := fun h => danielReading (bodilyRestriction human god h)

/-- II-II.23.1, arg. 2. Matthew 5 requires love for an enemy. One who returns no goodwill supplies an instance for testing whether every charitable love must be a directly reciprocated friendship. -/
theorem the_command_to_love_enemies_exceeds_the_range_of_direct_reciprocal_goodwill
    {P : Type}
    (lovesForGod returnsGoodwill : P → P → Prop)
    (person enemy : P)
    (matthew : lovesForGod person enemy)
    (hostility : ¬ returnsGoodwill enemy person) :
    ¬ (∀ p q, lovesForGod p q → returnsGoodwill q p) := fun h => hostility (h person enemy matthew)

/-- II-II.23.1, arg. 3. The objection uses Jerome to exclude utility and pleasure and takes love of a sinner to be excluded from friendship of virtue. -/
theorem the_threefold_division_would_exclude_charity_if_each_relation_had_to_fit_one_of_the_objectors_restricted_kinds
    {R : Type}
    (friendship useful pleasant virtuous : R → Prop)
    (charitableRelation : R)
    (division : ∀ r, friendship r → useful r ∨ pleasant r ∨ virtuous r)
    (jerome : ¬ useful charitableRelation ∧ ¬ pleasant charitableRelation)
    (sinnerObjection : ¬ virtuous charitableRelation) :
    ¬ friendship charitableRelation := fun h => (division charitableRelation h).elim jerome.1 (fun rest => rest.elim jerome.2 sinnerObjection)

/-- II-II.23.1, s. c.. Aquinas cites John 15 and takes charity as the ground of the disciples’ being called friends. -/
theorem johns_change_from_servants_to_friends_is_read_as_describing_a_relation_grounded_in_charity
    {P : Type}
    (calledFriend charityGrounded : P → Prop)
    (disciple : P)
    (john : calledFriend disciple)
    (interpretation : ∀ p, calledFriend p → charityGrounded p) :
    ∃ p, calledFriend p ∧ charityGrounded p := ⟨disciple, john, interpretation disciple john⟩

/-- II-II.23.1, ad 1. Aquinas reads Philippians 3 on heavenly citizenship as a present imperfect spiritual fellowship and Revelation on vision as its fulfillment. The earlier definition of friendship requires shared good and goodwill in both directions. -/
theorem shared_spiritual_life_can_ground_friendship_in_the_absence_of_bodily_company
    {P G : Type} (wishes : P → P → Prop) (shares : P → G → Prop)
    (communicates : P → P → G → Prop) (bodilyCompany : P → P → Prop)
    (god human : P) (beatitude : G)
    (divineLove : wishes god human) (humanLove : wishes human god)
    (fellowship : communicates god human beatitude)
    (sharedGood : ∀ giver receiver g, communicates giver receiver g →
      shares giver g ∧ shares receiver g)
    (noBodilyCompany : ¬ bodilyCompany human god) :
    Aquinas.CharityAsFriendship.FriendsThrough wishes shares beatitude human god ∧
    ¬ bodilyCompany human god :=
  ⟨Aquinas.CharityAsFriendship.reciprocity_and_communicated_beatitude_ground_friendship
    wishes shares communicates god human beatitude divineLove humanLove fellowship sharedGood,
   noBodilyCompany⟩

/-- II-II.23.1, ad 2. Aquinas compares loving those who belong to a human friend with loving an enemy in relation to God. -/
theorem the_extension_of_friendship_through_a_friend_can_include_an_enemy_who_does_not_reciprocate
    {P : Type}
    (friends belongsTo lovedForFriendsSake returnsGoodwill : P → P → Prop)
    (person god enemy : P)
    (principal : friends person god)
    (relation : belongsTo enemy god)
    (extension : ∀ p q r, friends p q → belongsTo r q → lovedForFriendsSake p r)
    (hostility : ¬ returnsGoodwill enemy person) :
    ∃ q, lovedForFriendsSake person q ∧ ¬ returnsGoodwill q person := ⟨enemy, extension person god enemy principal relation, hostility⟩

/-- II-II.23.1, ad 3. The reply distinguishes the principal person loved in friendship of virtue from those loved in relation to that person. -/
theorem a_secondary_recipient_of_love_can_lack_the_virtue_that_qualifies_the_principal_friend
    {P : Type}
    (principalFriend virtuous : P → Prop)
    (relatedTo : P → P → Prop)
    (loveThroughFriend : P → Prop)
    (friend neighbor : P)
    (friendship : principalFriend friend)
    (related : relatedTo neighbor friend)
    (extension : ∀ p q, principalFriend p → relatedTo q p → loveThroughFriend q)
    (personalFault : ¬ virtuous neighbor) :
    ¬ (∀ p, loveThroughFriend p → virtuous p) := fun h => personalFault (h neighbor (extension friend neighbor friendship related))

/-- II-II.23.2, arg. 1. Aquinas’s objector appeals to Augustine on loving the charity by which one loves the neighbor. The proof applies the corresponding inference from Lombard I.17.1 with the numerical identification as an explicit premise. -/
theorem the_augustinian_argument_from_neighbor_love_reuses_lombards_identification_of_charity_and_god
    {P O : Type}
    (lover : P)
    (neighbor charity god : O)
    (loves : P → O → Prop)
    (neighborLove : loves lover neighbor)
    (reflection : ∀ p, loves p neighbor → loves p charity)
    (identityPremise : charity = god) :
    loves lover god := Lombard.loving_the_charity_of_neighbor_love_reaches_god_on_lombards_reading lover neighbor charity god loves neighborLove reflection identityPremise

/-- II-II.23.2, arg. 2. Deuteronomy 30 and First John 3 support the life language. The objection assimilates God as giver of life to charity as the life by which the soul is alive. -/
theorem calling_god_and_charity_life_would_identify_them_if_giving_life_had_one_undifferentiated_unique_subject
    {C P : Type}
    (givesLifeTo : C → P → Prop)
    (god charity : C)
    (soul : P)
    (deuteronomy : givesLifeTo god soul)
    (johannineReading : givesLifeTo charity soul)
    (uniqueness : ∀ x y p, givesLifeTo x p → givesLifeTo y p → x = y) :
    god = charity := uniqueness god charity soul deuteronomy johannineReading

/-- II-II.23.2, arg. 3. The objection attributes infinite power to what unites the soul to infinite good and excludes every creature from intrinsic infinite power. -/
theorem the_inference_from_an_infinite_end_to_an_uncreated_form_requires_intrinsic_infinite_power_in_the_form
    {C : Type}
    (reachesInfiniteGood intrinsicallyInfinite created : C → Prop)
    (charity : C)
    (endReached : reachesInfiniteGood charity)
    (transfer : ∀ c, reachesInfiniteGood c → intrinsicallyInfinite c)
    (creaturelyLimit : ∀ c, created c → ¬ intrinsicallyInfinite c) :
    ¬ created charity := fun h => creaturelyLimit charity h (transfer charity endReached)

/-- II-II.23.2, s. c.. Aquinas cites Augustine on charity as a movement of the soul directed to enjoying God for God’s sake. -/
theorem augustines_description_in_on_christian_doctrine_classifies_the_movement_to_enjoy_god_as_created
    {A : Type}
    (movementOfSoul divineEnjoyment created : A → Prop)
    (charityAct : A)
    (augustine : movementOfSoul charityAct ∧ divineEnjoyment charityAct)
    (createdMovement : ∀ a, movementOfSoul a → created a) :
    ∃ a, divineEnjoyment a ∧ created a := ⟨charityAct, augustine.2, createdMovement charityAct augustine.1⟩

/-- Two ways the word charity is used in the reply, distinguishing the
source from the received form by which a person acts. -/
inductive CharityUnderADescription (P : Type) where
  | divineSource
  | receivedForm (bearer : P)

def sourceOf {P : Type} (_description : CharityUnderADescription P) :
    CharityUnderADescription P := .divineSource

/-- II-II.23.2, ad 1. Aquinas compares charity with wisdom and goodness as participated. This two-description model tests the inference from common divine origin to numerical identity. -/
theorem common_divine_origin_can_be_modeled_without_numerical_identity_of_the_received_form_with_its_source
    {P : Type} (person : P) :
    sourceOf (.receivedForm person) = sourceOf (.divineSource : CharityUnderADescription P) ∧
    (CharityUnderADescription.receivedForm person) ≠ .divineSource := by
  constructor
  · rfl
  · intro equality
    cases equality

/-- II-II.23.2, ad 2. In the reply God gives life as efficient cause, and charity gives life to the soul as its form. Giving life in the two relations fails the objection’s uniqueness test. -/
theorem efficient_and_formal_life_giving_need_not_have_identical_bearers
    {C P : Type}
    (efficient formal : C → P → Prop)
    (god charity : C)
    (soul : P)
    (divineCausation : efficient god soul)
    (inwardForm : formal charity soul)
    (distinction : god ≠ charity) :
    ¬ (∀ x y p, efficient x p → formal y p → x = y) := fun h => distinction (h god charity soul divineCausation inwardForm)

/-- II-II.23.2, ad 3. Aquinas assigns the efficacy of the form to the agent introducing it, so the infinite good attained bears witness to the agent’s power. -/
theorem the_source_of_a_forms_efficacy_can_have_a_power_not_intrinsic_to_the_form
    {C G : Type}
    (producedBy : C → C → Prop)
    (unitesTo : C → G → Prop)
    (efficaciousFor : C → G → Prop)
    (form agent : C)
    (god : G)
    (inductionOfForm : producedBy form agent)
    (unionWithGod : unitesTo form god)
    (receivedEfficacy : ∀ f a g, producedBy f a → unitesTo f g → efficaciousFor a g) :
    efficaciousFor agent god := receivedEfficacy form agent god inductionOfForm unionWithGod

/-- II-II.23.3, arg. 1. The objection observes that friendship is not enumerated with moral or intellectual virtues and extends this observation to charity. -/
theorem absence_from_the_philosophers_two_lists_excludes_friendship_only_if_those_lists_are_exhaustive
    {H : Type}
    (moral intellectual virtue : H → Prop)
    (friendship : H)
    (twoLists : ¬ moral friendship ∧ ¬ intellectual friendship)
    (exhaustive : ∀ h, virtue h → moral h ∨ intellectual h) :
    ¬ virtue friendship := fun h => (exhaustive friendship h).elim twoLists.1 twoLists.2

/-- II-II.23.3, arg. 2. The objection reads Aristotle’s description of virtue as the utmost of a power in a temporal or causal sense and takes joy and peace to follow love. -/
theorem putting_joy_after_love_excludes_love_as_virtue_only_if_last_means_last_effect
    {H : Type}
    (hasFurtherEffect virtue : H → Prop)
    (love : H)
    (subsequentJoy : hasFurtherEffect love)
    (lastEffectReading : ∀ h, virtue h → ¬ hasFurtherEffect h) :
    ¬ virtue love := fun h => lastEffectReading love h subsequentJoy

/-- II-II.23.3, arg. 3. The objection uses the nobility it ascribes to charity and treats a ranking by mode of existence as an unqualified ranking. -/
theorem a_ranking_of_every_accident_below_its_subject_would_exclude_charity_as_an_accidental_habit
    {H : Type}
    (accident surpassesSubject virtue : H → Prop)
    (charity : H)
    (nobility : surpassesSubject charity)
    (accidentRule : ∀ h, accident h → ¬ surpassesSubject h)
    (virtueHabit : ∀ h, virtue h → accident h) :
    ¬ virtue charity := fun h => accidentRule charity (virtueHabit charity h) nobility

/-- II-II.23.3, s. c.. The authority in On the Morals of the Catholic Church identifies charity as the virtue by which a rightly directed affection unites us to God. -/
theorem augustine_attributes_the_union_with_god_to_a_right_affection_of_love
    {A : Type}
    (affectionOfCharity rightlyDirected unitesToGod : A → Prop)
    (love : A)
    (charity : affectionOfCharity love)
    (augustine : ∀ a, affectionOfCharity a → rightlyDirected a ∧ unitesToGod a) :
    ∃ a, rightlyDirected a ∧ unitesToGod a := ⟨love, augustine love charity⟩

/-- II-II.23.3, ad 1. One reading of Aristotle offered in the reply distinguishes the friendship or generosity of an act toward another from justice under the aspect of legal debt. -/
theorem giving_a_free_benefit_to_another_need_not_be_discharging_a_legal_debt
    {A : Type}
    (offeredAsBenefit legallyOwed : A → Prop)
    (favor : A)
    (gift : offeredAsBenefit favor)
    (freeGift : ¬ legallyOwed favor) :
    ¬ (∀ a, offeredAsBenefit a → legallyOwed a) := fun h => freeGift (h favor gift)

/-- II-II.23.3, ad 2. The reply distinguishes what is last in an order of effects from an excellence or utmost perfection of a power. -/
theorem having_a_later_effect_is_compatible_with_perfection_of_the_power_producing_it
    {A : Type}
    (perfectsPower producesLaterJoy : A → Prop)
    (love : A)
    (excellence : perfectsPower love)
    (joy : producesLaterJoy love) :
    ¬ (∀ a, producesLaterJoy a → ¬ perfectsPower a) := fun h => h love joy excellence

/-- II-II.23.3, ad 3. Aquinas distinguishes the dependent existence of an accident from the worth of the likeness it receives, as he illustrates through light in a transparent medium. -/
theorem inhering_in_a_subject_can_coexist_with_a_likeness_received_from_a_higher_source
    {F S : Type}
    (inheresIn : F → S → Prop)
    (receivedFromAbove hasHigherLikeness : F → Prop)
    (light : F)
    (transparent : S)
    (inherence : inheresIn light transparent)
    (illumination : receivedFromAbove light)
    (participation : ∀ f, receivedFromAbove f → hasHigherLikeness f) :
    ∃ f s, inheresIn f s ∧ hasHigherLikeness f := ⟨light, transparent, inherence, participation light illumination⟩

/-- II-II.23.4, arg. 1. The objection cites Jerome and Augustine on charity or ordered love in accounts of virtue generally. -/
theorem the_definition_objection_excludes_specificity_only_if_no_specific_virtue_can_enter_a_general_definition
    {V : Type}
    (inGeneralDefinition specific : V → Prop)
    (charity : V)
    (authorities : inGeneralDefinition charity)
    (definitionalRule : ∀ v, inGeneralDefinition v → ¬ specific v) :
    ¬ specific charity := definitionalRule charity authorities

/-- II-II.23.4, arg. 2. The objection reads First Corinthians 13 and 16 as extending charity to all actions and takes this to exclude a special virtue. -/
theorem having_general_scope_excludes_a_special_virtue_only_if_commanding_and_eliciting_are_identified
    {V A : Type}
    (governs elicits : V → A → Prop)
    (special : V → Prop)
    (charity : V)
    (paul : ∀ a, governs charity a)
    (identification : ∀ v a, governs v a → elicits v a)
    (everyAct : ∀ v, (∀ a, elicits v a) → ¬ special v) :
    ¬ special charity := everyAct charity (fun a => identification charity a (paul a))

/-- II-II.23.4, arg. 3. The objection invokes Augustine’s description of the general command to love. -/
theorem a_general_command_yields_a_general_virtue_only_if_the_scope_of_the_precept_fixes_its_species
    {V : Type}
    (universallyCommanded generalVirtue : V → Prop)
    (charity : V)
    (augustine : universallyCommanded charity)
    (scopeRule : ∀ v, universallyCommanded v → generalVirtue v) :
    generalVirtue charity := scopeRule charity augustine

/-- II-II.23.4, s. c.. First Corinthians 13 counts the three. The argument understands them as members at the same level of classification. -/
theorem pauls_enumeration_with_faith_and_hope_grants_charity_a_specific_place_under_the_rule_of_coordination
    {V : Type}
    (numberedWithSpecificVirtues generalGenus : V → Prop)
    (charity : V)
    (enumeration : numberedWithSpecificVirtues charity)
    (coordination : ∀ v, numberedWithSpecificVirtues v → ¬ generalGenus v) :
    ¬ generalGenus charity := coordination charity enumeration

/-- II-II.23.4, ad 1. The reply compares prudence in the definition of moral virtue with charity as a condition on virtue in its full sense. -/
theorem mention_in_a_definition_can_record_a_dependency_without_making_two_virtues_identical
    {V : Type}
    (dependsOn namedInAccount : V → V → Prop)
    (moral prudence : V)
    (practicalReason : dependsOn moral prudence)
    (account : ∀ x y, dependsOn x y → namedInAccount y x)
    (distinction : moral ≠ prudence) :
    ∃ x y, namedInAccount y x ∧ x ≠ y := ⟨moral, prudence, account moral prudence practicalReason, distinction⟩

/-- II-II.23.4, ad 2. Aquinas compares the commanding art of military organization and horsemanship to charity directing acts elicited by other virtues. -/
theorem the_art_responsible_for_a_final_end_can_direct_an_act_proper_to_a_subordinate_art
    {V A : Type}
    (directs elicits : V → A → Prop)
    (directingArt subordinateArt : V)
    (act : A)
    (command : directs directingArt act)
    (localOperation : elicits subordinateArt act)
    (distinctArts : directingArt ≠ subordinateArt) :
    ¬ (∀ v w a, directs v a → elicits w a → v = w) := fun h => distinctArts (h directingArt subordinateArt act command localOperation)

/-- II-II.23.4, ad 3. The reply uses First Timothy 1 to identify charity as the end to which different commands are referred. -/
theorem all_precepts_can_have_charity_as_end_without_being_one_and_the_same_precept
    {C G : Type}
    (endOf : C → G)
    (first second : C)
    (charity : G)
    (sharedEnd : ∀ c, endOf c = charity)
    (distinctCommands : first ≠ second) :
    ¬ (∀ x y, endOf x = endOf y → x = y) := fun h => distinctCommands (h first second ((sharedEnd first).trans (sharedEnd second).symm))

end Aquinas.FriendshipAndParticipationDisputed
