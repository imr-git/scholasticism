import Scholasticism.Lombard.PerseveranceAndDivineLoveArguments
import Scholasticism.Lombard.WisdomAndConnectedVirtuesArguments
import Scholasticism.Aquinas.TheBeneficiaryOfGraceAndTheCooperationOfTheWill

namespace Aquinas.TheFiveEffectsOfGraceAndTheNineGiftsOfService

/-- I-II.111.3, arg. 1. First John 4:10 gives priority to God’s love. The objection transfers its priority to every particular effect of love. -/
theorem the_priority_of_gods_love_carries_over_to_every_temporal_effect_only_if_cause_and_effect_have_the_same_order
    {E : Type}
    (love gift : E)
    (subsequent : E → Prop)
    (initiative : ¬ subsequent love)
    (transfer : subsequent gift → subsequent love) :
    ¬ subsequent gift := fun h => initiative (transfer h)

/-- I-II.111.3, ad 1. The cause can be prevenient in every instance while an effect admits distinct relations to other effects. -/
theorem a_temporal_effect_of_eternal_love_can_follow_one_created_event_and_precede_another
    {E : Type}
    (love early effect later : E)
    (causes before : E → E → Prop)
    (source : causes love effect)
    (first : before early effect)
    (second : before effect later)
    (orderOfTime : ∀ a b, before a b → ¬ before b a) :
    causes love effect ∧ (before early effect ∧ before effect later) ∧ ¬ before effect early := ⟨source,⟨first,second⟩,orderOfTime early effect first⟩

/-- I-II.111.3, arg. 2. Second Corinthians 12:9 asserts sufficiency. The objection assumes priority and posteriority would relate the one gift to itself. -/
theorem one_sufficient_gift_cannot_be_earlier_and_later_than_itself_in_one_and_the_same_respect
    {G : Type}
    (one : G)
    (before : G → G → Prop)
    (irrefl : ∀ g, ¬ before g g) :
    ¬ (before one one ∧ before one one) := fun h => irrefl one h.1

/-- I-II.111.3, ad 2. Aquinas argues by analogy with charity in the way and in glory. Persistence of the same gift of light is an additional premise and is explicit in the conclusion. -/
theorem as_charity_can_abide_after_imperfection_ceases_the_light_of_grace_can_be_perfected_without_a_second_numerical_gift
    {S G : Type}
    (way glory : S)
    (lightAt : S → G)
    (love imperfect : S → Prop)
    (journey : love way ∧ imperfect way)
    (arrival : love glory ∧ ¬ imperfect glory)
    (continuity : lightAt glory = lightAt way) :
    ((love way ∧ love glory) ∧ ¬ (∀ t, love t → imperfect t)) ∧ lightAt glory = lightAt way := ⟨Lombard.abiding_love_can_lose_its_imperfection_without_the_love_itself_ceasing way glory love imperfect journey arrival,continuity⟩

/-- I-II.111.3, arg. 3. The objection moves from numerically many effects to as many species. The result identifies the one-to-one assumption required for that movement. -/
theorem counting_a_new_kind_for_every_successive_act_would_require_an_injection_from_acts_to_kinds
    {A K : Type}
    (earlier later : A)
    (kindOf : A → K)
    (distinct : earlier ≠ later)
    (uniqueness : ∀ a b, kindOf a = kindOf b → a = b) :
    kindOf earlier ≠ kindOf later := fun eq => distinct (uniqueness earlier later eq)

/-- I-II.111.3, ad 3. Repeated acts of one kind can stand in an order of before and after. Aquinas uses this to allow indefinitely many instances of finitely specified kinds. -/
theorem two_distinct_acts_of_one_kind_refute_the_count_of_species_by_the_number_of_acts
    {A K : Type}
    (first second : A)
    (kindOf : A → K)
    (before : A → A → Prop)
    (order : before first second)
    (irrefl : ∀ x, ¬ before x x)
    (repetition : kindOf first = kindOf second) :
    (first ≠ second ∧ kindOf first = kindOf second) ∧ ¬ (∀ x y, kindOf x = kindOf y → x = y) := by
  have d : first ≠ second := fun eq => irrefl second (eq ▸ order)
  exact ⟨⟨d,repetition⟩,fun all => d (all first second repetition)⟩

/-- I-II.111.3, s. c.. Aquinas juxtaposes two psalms. The order concerns the proper effects of one mercy, relative to a person’s path. -/
theorem the_psalms_can_name_the_same_mercy_as_going_before_and_following_with_different_terms_of_comparison
    {E : Type}
    (mercy first middle last : E)
    (fromMercy precedes : E → E → Prop)
    (unity : fromMercy first mercy ∧ fromMercy last mercy)
    (anticipation : precedes first middle)
    (accompaniment : precedes middle last) :
    (fromMercy first mercy ∧ precedes first middle) ∧ (fromMercy last mercy ∧ precedes middle last) := ⟨⟨unity.1,anticipation⟩,unity.2,accompaniment⟩

/-- I-II.111.3, co.. The five named effects form a series. Willing is subsequent to healing and prevenient to the deed, while the deed mediates the order to perseverance and eventual glory. -/
theorem healing_willing_doing_persevering_and_glory_support_relative_priority_at_each_interior_stage
    {E : Type}
    (h w d p g : E)
    (before : E → E → Prop)
    (healing : before h w)
    (willing : before w d)
    (deed : before d p)
    (perseverance : before p g)
    (transitive : ∀ x y z, before x y → before y z → before x z) :
    (before h w ∧ before w d ∧ before h d) ∧ (before d p ∧ before p g ∧ before d g) ∧ before h g := by
  have first := Aquinas.MoralGraceDivisions.one_effect_can_be_prevenient_and_subsequent_relatively before h w d healing willing transitive
  have last := Aquinas.MoralGraceDivisions.one_effect_can_be_prevenient_and_subsequent_relatively before d p g deed perseverance transitive
  exact ⟨first,last,transitive h d g first.2.2 last.2.2⟩

/-- I-II.111.4, arg. 1. The objection assumes that technical gratis data covers every unearned good of body or soul. -/
theorem an_inventory_of_charisms_would_have_to_include_all_bodily_endowments_only_if_every_unearned_benefit_were_a_charism
    {G : Type}
    (naturalBenefit : G)
    (freelyGiven inInventory : G → Prop)
    (benefit : freelyGiven naturalBenefit)
    (unrestricted : ∀ g, freelyGiven g → inInventory g) :
    inInventory naturalBenefit := unrestricted naturalBenefit benefit

/-- I-II.111.4, ad 1. The limiting criterion is the exceeding of ordinary natural capacity for this service. A natural good can still be given freely in the wider sense. -/
theorem a_fishermans_abundance_of_doctrinal_speech_exceeds_the_natural_endowments_on_which_the_objection_relied
    {G : Type}
    (teaching naturalGood : G)
    (freelyGiven exceedsNature charismatic : G → Prop)
    (contrastOfGoods : freelyGiven teaching ∧ exceedsNature teaching ∧ freelyGiven naturalGood ∧ ¬ exceedsNature naturalGood)
    (scope : ∀ g, charismatic g → exceedsNature g) :
    (freelyGiven teaching ∧ exceedsNature teaching) ∧ ¬ (∀ g, freelyGiven g → charismatic g) := ⟨⟨contrastOfGoods.1,contrastOfGoods.2.1⟩,fun all => contrastOfGoods.2.2.2 (scope naturalGood (all naturalGood contrastOfGoods.2.2.1))⟩

/-- I-II.111.4, arg. 2. Romans 5:1 concerns justification by faith. The objection applies its sense of faith to the gift in Paul’s list. -/
theorem faith_would_be_outside_the_list_if_its_justifying_and_teaching_uses_were_the_same_description
    {G : Type}
    (faith : G)
    (justifies byOfficeForOthers : G → Prop)
    (romans : justifies faith)
    (opposition : ∀ g, justifies g → ¬ byOfficeForOthers g) :
    ¬ byOfficeForOthers faith := opposition faith romans

/-- I-II.111.4, ad 2. The technical enumeration takes faith as supereminent certainty disposing to teach, while hope and charity as such belong to appetite ordered to God. -/
theorem the_special_certainty_enabling_a_person_to_teach_exceeds_the_faith_that_one_must_personally_have
    {P : Type}
    (teacher learner : P)
    (believes canTeach certainForTeaching : P → Prop)
    (ready : certainForTeaching teacher)
    (capacity : ∀ p, certainForTeaching p → canTeach p)
    (learnerCase : believes learner ∧ ¬ canTeach learner) :
    canTeach teacher ∧ ¬ (∀ p, believes p → certainForTeaching p) := ⟨capacity teacher ready,fun all => learnerCase.2 (capacity learner (all learner learnerCase.1))⟩

/-- I-II.111.4, arg. 3. Healing and tongues can count as miracles; Daniel 1:17 concerns learning and wisdom. The objection infers redundancy in a functional inventory. -/
theorem shared_membership_in_a_broad_class_excludes_a_separate_entry_only_if_every_special_office_is_counted_under_the_broad_name_alone
    {G : Type}
    (healing : G)
    (miraculous separatelyListed : G → Prop)
    (common : miraculous healing)
    (exhaustiveName : ∀ g, miraculous g → ¬ separatelyListed g) :
    ¬ separatelyListed healing := exhaustiveName healing common

/-- I-II.111.4, ad 3. Aquinas distinguishes the special ground of persuasion in recovered bodily health. A shared genus alone cannot remove that difference of office. -/
theorem a_healing_can_be_a_sign_in_general_and_have_a_distinct_appeal_as_a_benefit_to_its_recipient
    {G : Type}
    (healing : G)
    (sign benefitsBody speciallyCommends : G → Prop)
    (twoRespects : sign healing ∧ benefitsBody healing)
    (purpose : ∀ g, sign g → benefitsBody g → speciallyCommends g) :
    (sign healing ∧ speciallyCommends healing) ∧ ¬ (∀ g, sign g → ¬ speciallyCommends g) := by
  have p := purpose healing twoRespects.1 twoRespects.2
  exact ⟨⟨twoRespects.1,p⟩,fun all => all healing twoRespects.1 p⟩

/-- I-II.111.4, arg. 4. The objection transfers wisdom and knowledge as gifts of the Spirit without a restriction to their communicative abundance. -/
theorem listing_every_gift_of_the_spirit_as_a_teaching_charism_would_also_require_placing_fortitude_and_fear_in_that_list
    {G : Type}
    (fortitude fear : G)
    (giftOfSpirit inTeachingList : G → Prop)
    (otherGifts : giftOfSpirit fortitude ∧ giftOfSpirit fear)
    (rule : ∀ g, giftOfSpirit g → inTeachingList g) :
    inTeachingList fortitude ∧ inTeachingList fear := ⟨rule fortitude otherGifts.1,rule fear otherGifts.2⟩

/-- I-II.111.4, ad 4. Lombard III.35 and Aquinas both quote Augustine Trinity XIV.1.3. Aquinas uses the word of wisdom or knowledge to mark an abundance for communicating what is believed. -/
theorem discernment_in_a_believer_does_not_by_itself_supply_the_word_of_knowledge_for_teaching_and_defending_the_faith
    {P : Type}
    (believer : P)
    (strongFaith discerns teachingScience instructs defends wordOfKnowledge : P → Prop)
    (faith : strongFaith believer)
    (discernment : discerns believer)
    (distribution : ¬ teachingScience believer)
    (competence : ∀ p, teachingScience p ↔ instructs p ∧ defends p)
    (speech : ∀ p, wordOfKnowledge p → instructs p ∧ defends p) :
    (strongFaith believer ∧ discerns believer ∧ ¬ (instructs believer ∧ defends believer)) ∧ ¬ wordOfKnowledge believer := by
  have augustine := Lombard.a_believer_may_know_what_to_believe_without_mastering_its_explanation_and_defense believer strongFaith discerns teachingScience instructs defends faith discernment distribution competence
  exact ⟨augustine.1,fun w => augustine.1.2.2 (speech believer w)⟩

inductive PaulineGift where
  | wordOfWisdom | wordOfKnowledge | certitudeOfFaith | healing | mightyWorks
  | prophecy | discerningSpirits | kindsOfTongues | interpretation
  deriving DecidableEq

inductive TaskOfInstruction where
  | knowing | confirming | communicating
  deriving DecidableEq

def teachingTask : PaulineGift → TaskOfInstruction
  | .wordOfWisdom | .wordOfKnowledge | .certitudeOfFaith => .knowing
  | .healing | .mightyWorks | .prophecy | .discerningSpirits => .confirming
  | .kindsOfTongues | .interpretation => .communicating

def paulineOrder : List PaulineGift :=
  [.wordOfWisdom, .wordOfKnowledge, .certitudeOfFaith, .healing, .mightyWorks,
   .prophecy, .discerningSpirits, .kindsOfTongues, .interpretation]

/-- I-II.111.4, s. c.. The finite type represents the list of 1 Corinthians 12:8–10 in its cited order. Its completeness is restricted to the nine names in that list. -/
theorem pauls_nine_named_manifestations_in_first_corinthians_twelve_are_distinct_entries_in_the_transmitted_list
    (g : PaulineGift) :
    paulineOrder.length = 9 ∧ paulineOrder.Nodup ∧ g ∈ paulineOrder := by
  cases g <;> decide

/-- I-II.111.4, co.. Aquinas classifies the nine terms according to knowledge required to teach, confirmation of the teaching, and making it understood. The classification interprets the Pauline list. -/
theorem the_nine_manifestations_have_three_distinguishable_teaching_tasks_with_three_four_and_two_entries
    (g : PaulineGift) :
    (teachingTask g = .knowing ↔ g = .wordOfWisdom ∨ g = .wordOfKnowledge ∨ g = .certitudeOfFaith) ∧ (teachingTask g = .confirming ↔ g = .healing ∨ g = .mightyWorks ∨ g = .prophecy ∨ g = .discerningSpirits) ∧ (teachingTask g = .communicating ↔ g = .kindsOfTongues ∨ g = .interpretation) := by
  cases g <;> decide

/-- I-II.111.5, arg. 1. The objector applies Aristotle’s comparison of political and individual good to two ends under a contested description. -/
theorem an_argument_from_the_common_good_of_the_church_ranks_the_charism_higher_only_if_sanctification_reaches_a_merely_private_good
    {G : Type}
    (ministry unionWithGod : G)
    (communal privateEnd : G → Prop)
    (higher : G → G → Prop)
    (publicService : communal ministry)
    (privateOnly : privateEnd unionWithGod)
    (priority : ∀ x y, communal x → privateEnd y → higher x y) :
    higher ministry unionWithGod := priority ministry unionWithGod publicService privateOnly

/-- I-II.111.5, ad 1. Aquinas distinguishes the Church’s internal order and God as the common good beyond it. The Aristotelian analogy distinguishes an ordered group and its ruling end. -/
theorem the_internal_order_of_a_community_can_be_directed_to_a_common_good_beyond_the_community_itself
    {E : Type}
    (service ecclesialOrder god : E)
    (orderedTo : E → E → Prop)
    (serviceEnd : orderedTo service ecclesialOrder)
    (furtherEnd : orderedTo ecclesialOrder god)
    (transitive : ∀ a b c, orderedTo a b → orderedTo b c → orderedTo a c)
    (priority : ∀ x, ¬ orderedTo x x) :
    orderedTo service god ∧ ecclesialOrder ≠ god := ⟨transitive service ecclesialOrder god serviceEnd furtherEnd,fun h => priority god (h ▸ furtherEnd)⟩

/-- I-II.111.5, arg. 2. The objector takes the charismatic agent to communicate the very union which sanctifying grace gives its bearer. Only on that supposition does the comparison with a light source follow. -/
theorem the_analogy_of_a_luminous_body_illuminating_another_requires_the_same_perfection_to_be_communicated
    {G : Type}
    (ministry personal : G)
    (givesSamePerfection : G → G → Prop)
    (higher : G → G → Prop)
    (analogy : givesSamePerfection ministry personal)
    (ordering : ∀ x y, givesSamePerfection x y → higher x y) :
    higher ministry personal := ordering ministry personal analogy

/-- I-II.111.5, ad 2. The reply tests the crucial assumption about transmission. Human assistance in preparing for faith and actually producing union have different ranges. -/
theorem a_minister_can_prepare_someone_for_union_while_the_power_to_produce_that_union_remains_divine
    {A P : Type}
    (minister god : A)
    (learner : P)
    (prepares causesUnion : A → P → Prop)
    (teaching : prepares minister learner)
    (distinct : minister ≠ god)
    (exclusivity : ∀ a p, causesUnion a p → a = god) :
    (prepares minister learner ∧ ¬ causesUnion minister learner) ∧ ¬ (∀ a p, prepares a p → causesUnion a p) := by
  have n := fun h => distinct (exclusivity minister learner h)
  exact ⟨⟨teaching,n⟩,fun all => n (all minister learner teaching)⟩

/-- I-II.111.5, arg. 3. Reason and sensation supply the analogy. Rarity of distribution alone does not express the final ordering Aquinas invokes. -/
theorem from_a_rarer_role_to_higher_excellence_the_objector_needs_a_premise_ranking_every_specialized_gift_above_the_common_one
    {G : Type}
    (charisma sanctity : G)
    (rare common : G → Prop)
    (higher : G → G → Prop)
    (office : rare charisma)
    (shared : common sanctity)
    (ranking : ∀ x y, rare x → common y → higher x y) :
    higher charisma sanctity := ranking charisma sanctity office shared

/-- I-II.111.5, ad 3. Aquinas accepts that sensation is ordered to reason but reverses the relation in the grace example. The special office is for the good common to those united to God. -/
theorem what_is_shared_can_be_the_end_of_the_special_office_so_distribution_does_not_fix_precedence
    {G : Type}
    (ministry sanctity : G)
    (rare common : G → Prop)
    (serves higher : G → G → Prop)
    (distribution : rare ministry ∧ common sanctity)
    (endOfOffice : serves ministry sanctity)
    (rank : ∀ x y, serves x y → higher y x)
    (opposed : ∀ x y, higher x y → ¬ higher y x) :
    higher sanctity ministry ∧ ¬ (∀ x y, rare x → common y → higher x y) := by
  have priority := rank ministry sanctity endOfOffice
  exact ⟨priority,fun all => opposed sanctity ministry priority (all ministry sanctity distribution.1 distribution.2)⟩

/-- I-II.111.5, s. c.. The cross-chapter argument reads the final promise of 1 Corinthians 12 in the light of chapter 13. The identification of that way with charity is an exegetical premise. -/
theorem pauls_more_excellent_way_reinterprets_the_rank_of_the_preceding_list_through_his_discussion_of_charity
    {G : Type}
    (way charity charism : G)
    (higher : G → G → Prop)
    (transition : higher way charism)
    (identification : way = charity) :
    higher charity charism := identification ▸ transition

/-- I-II.111.5, co.. The comparison ranks the ends rather than what is more conspicuous in a minister. The chief good is relevant to both minister and learner. -/
theorem immediate_union_with_the_last_end_outweighs_a_service_whose_purpose_is_to_prepare_someone_for_that_union
    {G : Type}
    (sanctity service : G)
    (unites prepares : G → Prop)
    (higher : G → G → Prop)
    (union : unites sanctity)
    (ministry : prepares service)
    (priority : ∀ g h, unites g → prepares h → higher g h)
    (opposed : ∀ g h, higher g h → ¬ higher h g) :
    higher sanctity service ∧ ¬ higher service sanctity := by
  have p := Aquinas.MoralGraceDivisions.sanctifying_grace_has_priority_by_its_end unites prepares higher sanctity service union ministry priority
  exact ⟨p,opposed sanctity service p⟩

end Aquinas.TheFiveEffectsOfGraceAndTheNineGiftsOfService
