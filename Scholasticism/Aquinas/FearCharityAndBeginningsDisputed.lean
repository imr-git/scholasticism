import Scholasticism.Aquinas.ObjectsAndDirectionsOfFearDisputed

namespace Aquinas.FearCharityAndBeginningsDisputed

/-- II-II.19.5, arg. 1. The objection takes presence or absence of charity as the whole relevant difference between the respective kinds of fear, just as it is in the example of faith. -/
theorem identity_of_habit_across_formed_and_unformed_faith_transfers_to_fear_only_by_an_analogy
    {H K : Type}
    (kind : H → K)
    (formedFaith unformedFaith filial servile : H)
    (faithIdentity : kind formedFaith = kind unformedFaith)
    (parallel : kind formedFaith = kind unformedFaith → kind filial = kind servile) :
    kind filial = kind servile := parallel faithIdentity

/-- II-II.19.5, arg. 2. The two fears both relate to God, which the objection treats as sufficient for specific identity. -/
theorem a_single_material_object_would_identify_the_fears_only_if_it_uniquely_specified_their_kind
    {F G K : Type}
    (objectOf : F → G)
    (kind : F → K)
    (filial servile : F)
    (commonGod : objectOf filial = objectOf servile)
    (materialRule : ∀ x y, objectOf x = objectOf y → kind x = kind y) :
    kind filial = kind servile := materialRule filial servile commonGod

/-- II-II.19.5, arg. 3. The analogy compares hoping for fruition and hoping for another benefit with fearing separation and fearing punishment. -/
theorem unity_of_hope_across_two_benefits_gives_unity_of_fear_only_if_the_relations_to_god_match
    {G F : Type}
    (sharesGroundOfHope : G → G → Prop)
    (sharesGroundOfFear : F → F → Prop)
    (fruition benefit : G)
    (separation penalty : F)
    (unityOfHope : sharesGroundOfHope fruition benefit)
    (analogy : sharesGroundOfHope fruition benefit → sharesGroundOfFear separation penalty) :
    sharesGroundOfFear separation penalty := analogy unityOfHope

/-- II-II.19.5, s. c.. Augustine distinguishes the servile fear from the filial or chaste one. The conclusion is about the classification in his commentary. -/
theorem augustines_identification_of_two_fears_excludes_their_being_one_under_his_count
    {F K : Type}
    (augustinianKind : F → K)
    (servile filial : F)
    (first second : K)
    (firstEntry : augustinianKind servile = first)
    (secondEntry : augustinianKind filial = second)
    (twoKinds : first ≠ second) :
    servile ≠ filial := fun h => twoKinds (firstEntry.symm.trans ((congrArg augustinianKind h).trans secondEntry))

/-- II-II.19.5, ad 1. The reply grants that formed and unformed faith share their formal object. Penalty and fault supply different objects in the case of the fears. -/
theorem the_argument_from_faith_breaks_at_the_difference_of_formal_objects_in_fear
    {F E : Type}
    (objectOf : F → E)
    (servile filial : F)
    (penalty fault : E)
    (servileObject : objectOf servile = penalty)
    (filialObject : objectOf filial = fault)
    (differentEvils : penalty ≠ fault) :
    servile ≠ filial := Aquinas.HopeAndFear.penalty_and_offense_distinguish_the_formal_objects_of_fear objectOf servile filial penalty fault servileObject filialObject differentEvils

/-- II-II.19.5, ad 2. The reply compares motions from and toward whiteness. The same terminus can be the source in one relation and the end in another. -/
theorem a_common_terminus_can_enter_two_relations_in_opposed_directions
    {M T : Type}
    (source target : M → T)
    (outwards inwards : M)
    (white other : T)
    (departure : source outwards = white)
    (arrival : target inwards = white)
    (startsElsewhere : source inwards = other)
    (distinctTerms : white ≠ other) :
    source outwards = target inwards ∧ outwards ≠ inwards := ⟨departure.trans arrival.symm, fun e => distinctTerms (departure.symm.trans ((congrArg source e).trans startsElsewhere))⟩

/-- II-II.19.5, ad 3. Aquinas assigns God the role of source in hope for different benefits. In fearing fault one fears separation from God, which gives God a different role. -/
theorem several_goods_can_be_hoped_from_one_source_although_the_moral_evil_of_fault_has_another_origin
    {G P : Type}
    (hopedFrom causedBy : G → P → Prop)
    (fruition benefit fault : G)
    (god : P)
    (firstGood : hopedFrom fruition god)
    (secondGood : hopedFrom benefit god)
    (faultFromAgent : ¬ causedBy fault god) :
    (∃ p, hopedFrom fruition p ∧ hopedFrom benefit p) ∧ ¬ causedBy fault god := ⟨⟨god, firstGood, secondGood⟩, faultFromAgent⟩

/-- II-II.19.6, arg. 1. The objection cites the fear that prepares a place for charity and takes the referent of its expulsion as every fear of penalty. -/
theorem the_augustinian_expulsion_formula_excludes_all_penalty_fear_only_if_it_is_identified_with_what_is_expelled
    {P : Type}
    (inCharity hasPreparingFear fearsPenalty : P → Prop)
    (augustineReading : ∀ p, inCharity p → ¬ hasPreparingFear p)
    (identification : ∀ p, fearsPenalty p → hasPreparingFear p) :
    ∀ p, inCharity p → ¬ fearsPenalty p := fun p h f => augustineReading p h (identification p f)

/-- II-II.19.6, arg. 2. Romans 5 and Second Corinthians 3 supply the steps from charity to the Spirit’s presence and thence to liberty. -/
theorem freedom_in_the_spirit_rules_out_servitude_through_the_two_pauline_premises
    {P : Type}
    (inCharity hasSpirit freeInSpirit inServitude : P → Prop)
    (romans : ∀ p, inCharity p → hasSpirit p)
    (corinthians : ∀ p, hasSpirit p → freeInSpirit p)
    (opposition : ∀ p, freeInSpirit p → ¬ inServitude p) :
    ∀ p, inCharity p → ¬ inServitude p := fun p h => opposition p (corinthians p (romans p h))

/-- II-II.19.6, arg. 3. The objection combines concern for a penalty diminishing one’s own good with Augustine’s description of the City of God. -/
theorem the_argument_from_self_love_depends_on_identifying_ordinary_self_concern_with_the_rival_love_of_self
    {P : Type}
    (fearsPenalty lovesSelfAsFinal lovesGodAboveSelf : P → Prop)
    (identification : ∀ p, fearsPenalty p → lovesSelfAsFinal p)
    (twoCities : ∀ p, lovesGodAboveSelf p → ¬ lovesSelfAsFinal p) :
    ∀ p, lovesGodAboveSelf p → ¬ fearsPenalty p := fun p h f => twoCities p h (identification p f)

/-- II-II.19.6, s. c.. The authority reasons from the earlier classification as a gift and from the persistence of gifts under charity. -/
theorem the_gift_argument_preserves_the_feature_of_fear_attributed_to_the_spirit
    {F : Type}
    (fromSpirit persistsWithCharity : F → Prop)
    (fearOfPenalty : F)
    (gift : fromSpirit fearOfPenalty)
    (persistence : ∀ f, fromSpirit f → persistsWithCharity f) :
    persistsWithCharity fearOfPenalty := persistence fearOfPenalty gift

/-- II-II.19.6, ad 1. The reply reads the Augustinian text under the qualification inasmuch as it is servile. -/
theorem limiting_augustines_expulsion_to_servility_allows_penalty_to_remain_a_subordinate_evil
    {P : Type}
    (inCharity fearsPenalty makesPenaltyChief : P → Prop)
    (person : P)
    (love : inCharity person)
    (avoidance : fearsPenalty person)
    (order : ∀ p, inCharity p → ¬ makesPenaltyChief p) :
    fearsPenalty person ∧ ¬ makesPenaltyChief person := Aquinas.HopeAndFear.a_penalty_can_be_feared_under_charity_as_a_subordinate_evil inCharity fearsPenalty makesPenaltyChief person love avoidance order

/-- II-II.19.6, ad 2. The source gives one shared answer to the remaining two objections. Freedom and love of God can coexist with concern for a lesser good of one’s own. -/
theorem both_remaining_objections_target_a_servile_priority_and_leave_room_for_subordinate_self_concern
    {P : Type}
    (freeInSpirit lovesGodAboveSelf avoidsPenalty treatsSelfAsEnd : P → Prop)
    (person : P)
    (freedom : freeInSpirit person)
    (charity : lovesGodAboveSelf person)
    (concern : avoidsPenalty person)
    (order : ∀ p, lovesGodAboveSelf p → ¬ treatsSelfAsEnd p) :
    ∃ p, freeInSpirit p ∧ avoidsPenalty p ∧ ¬ treatsSelfAsEnd p := ⟨person, freedom, concern, order person charity⟩

/-- II-II.19.7, arg. 1. The objection equates beginning with constituent part and points to the different powers in which fear and wisdom reside. -/
theorem an_appetitive_act_cannot_be_a_part_of_wisdom_under_a_strictly_intellectual_part_test
    {A : Type}
    (appetitive intellectualPart startOfWisdom : A → Prop)
    (fear : A)
    (subjectOfFear : appetitive fear)
    (distinctPowers : ∀ a, appetitive a → ¬ intellectualPart a)
    (constituentReading : ∀ a, startOfWisdom a → intellectualPart a) :
    ¬ startOfWisdom fear := fun h => distinctPowers fear subjectOfFear (constituentReading fear h)

/-- II-II.19.7, arg. 2. Job 28 calls fear of God wisdom. The objection interprets the predication as numerical identity and invokes the irreflexivity of being a beginning. -/
theorem literal_identity_in_job_would_preclude_being_ones_own_beginning
    {X : Type}
    (begins : X → X → Prop)
    (fear wisdom : X)
    (literalIdentity : fear = wisdom)
    (priority : ∀ x, ¬ begins x x) :
    ¬ begins fear wisdom := fun h => priority wisdom (literalIdentity ▸ h)

/-- II-II.19.7, arg. 3. The objection takes being first without qualification to exclude anything preceding fear in any relevant order. -/
theorem an_earlier_faith_excludes_fear_only_as_an_absolutely_first_item
    {V : Type}
    (precedes : V → V → Prop)
    (absolutelyFirst : V → Prop)
    (faith fear : V)
    (priority : precedes faith fear)
    (firstCondition : ∀ v, absolutelyFirst v → ∀ w, ¬ precedes w v) :
    ¬ absolutelyFirst fear := fun h => firstCondition fear h faith priority

/-- II-II.19.7, s. c.. The Psalm names fear of the Lord the beginning of wisdom. Aquinas will distinguish the beginning of wisdom’s work from the principles of its knowledge. -/
theorem the_psalms_attribution_of_an_initial_role_to_fear_can_be_read_in_the_practical_order
    {V : Type}
    (namedAsBeginning practicalPreparation : V → Prop)
    (fear : V)
    (psalm : namedAsBeginning fear)
    (practicalReading : ∀ v, namedAsBeginning v → practicalPreparation v) :
    ∃ v, namedAsBeginning v ∧ practicalPreparation v := ⟨fear, psalm, practicalReading fear psalm⟩

/-- II-II.19.7, ad 1. The reply grants the objection’s conclusion about essence while retaining the practical beginning. -/
theorem exclusion_from_wisdoms_intellectual_essence_leaves_its_first_practical_operation_available
    {V : Type}
    (intellectualConstituent preparesPractice : V → Prop)
    (fear : V)
    (differentPower : ¬ intellectualConstituent fear)
    (preparation : preparesPractice fear) :
    ¬ (∀ v, preparesPractice v → intellectualConstituent v) := fun h => differentPower (h fear preparation)

/-- II-II.19.7, ad 2. Aquinas uses Sirach 1 to speak of the whole tree as present virtually in its root. This is the model for the predication in Job. -/
theorem the_root_image_preserves_its_initial_office_without_requiring_identity_with_the_whole_tree
    {X : Type}
    (givesRiseTo namedForWhole : X → X → Prop)
    (root tree : X)
    (origin : givesRiseTo root tree)
    (virtualPredication : ∀ x y, givesRiseTo x y → namedForWhole x y)
    (parts : root ≠ tree) :
    ∃ x y, namedForWhole x y ∧ x ≠ y := ⟨root, tree, virtualPredication root tree origin, parts⟩

/-- II-II.19.7, ad 3. Aquinas distinguishes faith as supplying principles from fear as initiating the practice directed by wisdom. -/
theorem faith_and_fear_can_each_be_a_beginning_with_different_offices
    {V : Type}
    (suppliesArticles initiatesPractice : V → Prop)
    (faith fear : V)
    (principles : suppliesArticles faith)
    (operation : initiatesPractice fear)
    (offices : ¬ suppliesArticles fear) :
    faith ≠ fear ∧ initiatesPractice fear := Aquinas.HopeAndFear.a_first_operation_and_a_first_principle_have_different_roles suppliesArticles initiatesPractice faith fear principles operation offices

/-- II-II.19.8, arg. 1. The objection combines filial fear’s origin in love with Sirach’s description of fear as the beginning of love. -/
theorem beginnings_and_effects_of_love_are_distinct_under_one_asymmetric_order
    {V : Type}
    (begins : V → V → Prop)
    (initial filial love : V)
    (sirach : begins initial love)
    (filialOrigin : begins love filial)
    (asymmetry : ∀ x y, begins x y → ¬ begins y x) :
    initial ≠ filial := fun h => asymmetry filial love (h ▸ sirach) filialOrigin

/-- II-II.19.8, arg. 2. The objection treats attending to a penalty as sufficient to give the same specific identity as servile fear. -/
theorem the_shared_penalty_object_gives_the_objection_only_if_it_identifies_initial_fear_with_servile_fear
    {F K : Type}
    (kind : F → K)
    (fearsPenalty : F → Prop)
    (initial servile filial : F)
    (commonPenalty : fearsPenalty initial ∧ fearsPenalty servile)
    (identification : ∀ x y, fearsPenalty x → fearsPenalty y → kind x = kind y)
    (priorDistinction : kind servile ≠ kind filial) :
    kind initial ≠ kind filial := fun h => priorDistinction ((identification initial servile commonPenalty.1 commonPenalty.2).symm.trans h)

/-- II-II.19.8, arg. 3. The objection supposes that what lies between two extremes must differ from both in the same way. -/
theorem the_midpoint_objection_uses_a_symmetric_conception_of_intermediation
    {F K : Type}
    (kind : F → K)
    (between : F → F → F → Prop)
    (initial servile filial : F)
    (middle : between initial servile filial)
    (symmetricModel : ∀ m x y, between m x y → kind m ≠ kind x ∧ kind m ≠ kind y) :
    kind initial ≠ kind filial := (symmetricModel initial servile filial middle).2

/-- II-II.19.8, s. c.. The authority cites Augustine to distinguish charity’s perfection and imperfection and invokes the persistence of substance across such a difference. -/
theorem difference_in_degree_of_charity_can_distinguish_stages_without_distinguishing_their_formal_object
    {F E D : Type}
    (objectOf : F → E)
    (degree : F → D)
    (beginning mature : F)
    (filialObject : objectOf beginning = objectOf mature)
    (distinctionOfDegree : degree beginning ≠ degree mature) :
    beginning ≠ mature ∧ objectOf beginning = objectOf mature := Aquinas.HopeAndFear.initial_and_perfect_filial_fear_can_differ_only_in_state objectOf degree beginning mature filialObject distinctionOfDegree

/-- II-II.19.8, ad 1. Aquinas distinguishes servile fear as ushering charity in from initial fear as ushering in mature charity. -/
theorem preparing_for_mature_charity_does_not_require_complete_absence_of_charity_at_the_beginning
    {P : Type}
    (hasCharity hasMatureCharity disposedToMaturity : P → Prop)
    (beginner : P)
    (love : hasCharity beginner)
    (imperfect : ¬ hasMatureCharity beginner)
    (growth : disposedToMaturity beginner) :
    ∃ p, hasCharity p ∧ disposedToMaturity p ∧ ¬ hasMatureCharity p := ⟨beginner, love, growth, imperfect⟩

/-- II-II.19.8, ad 2. Aquinas holds that a person with incipient charity can be moved both by love of justice and by fear of penalty. -/
theorem an_additional_penalty_motive_does_not_exclude_the_beginners_love_of_justice
    {P : Type}
    (lovesJustice fearsPenalty : P → Prop)
    (beginner : P)
    (love : lovesJustice beginner)
    (additionalMotive : fearsPenalty beginner) :
    ¬ (∀ p, fearsPenalty p → ¬ lovesJustice p) := fun h => h beginner additionalMotive love

/-- II-II.19.8, ad 3. The reply invokes the Metaphysics on the intermediate status of an imperfect being between nonbeing and fullness. -/
theorem a_stage_between_absence_and_maturity_can_share_the_kind_of_what_is_mature
    {S K : Type}
    (hasKind : S → K → Prop)
    (absent beginning mature : S)
    (filial : K)
    (initialForm : hasKind beginning filial)
    (completedForm : hasKind mature filial)
    (privation : ¬ hasKind absent filial) :
    ∃ k, hasKind beginning k ∧ hasKind mature k ∧ ¬ hasKind absent k := ⟨filial, initialForm, completedForm, privation⟩

end Aquinas.FearCharityAndBeginningsDisputed
