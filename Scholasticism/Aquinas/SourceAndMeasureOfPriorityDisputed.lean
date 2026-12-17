import Scholasticism.Aquinas.MercyFellowshipAndKindsOfLoveDisputed
import Scholasticism.Aquinas.CharityAndOrder

namespace Aquinas.SourceAndMeasureOfPriorityDisputed

/-- II-II.26.1, arg. 1. The objection observes no stated order in the other virtues and transfers its absence to charity as another virtue. -/
theorem the_analogy_with_another_virtue_needs_a_uniformity_assumption_about_order
    {H : Type}
    (virtue ordered : H → Prop)
    (charity other : H)
    (members : virtue charity ∧ virtue other)
    (otherCase : ¬ ordered other)
    (uniformity : ∀ a b, virtue a → virtue b → ordered a → ordered b) :
    ¬ ordered charity := fun h => otherCase (uniformity charity other members.1 members.2 h)

/-- II-II.26.1, arg. 2. The objection takes equal assent in faith as a model for love under the highest goodness. The analogy needs an assumption about ranking. -/
theorem uniform_assent_under_first_truth_would_transfer_to_love_only_if_the_two_habits_shared_the_relevant_measure
    {H : Type}
    (hasInternalRanking : H → Prop)
    (faith charity : H)
    (sameRankingPrinciple : H → H → Prop)
    (equalAssentReading : ¬ hasInternalRanking faith)
    (analogy : sameRankingPrinciple charity faith)
    (transfer : ∀ a b, sameRankingPrinciple a b → hasInternalRanking a → hasInternalRanking b) :
    ¬ hasInternalRanking charity := fun h => equalAssentReading (transfer charity faith analogy h)

/-- II-II.26.1, arg. 3. The objection attributes ordering to reason and takes an act of ordering to be necessary for any attribution of order. -/
theorem attributing_order_to_the_orderer_alone_would_exclude_order_in_a_habit_of_will
    {H : Type}
    (activelyOrders hasOrder : H → Prop)
    (charity : H)
    (location : ¬ activelyOrders charity)
    (exclusivity : ∀ h, hasOrder h → activelyOrders h) :
    ¬ hasOrder charity := fun h => location (exclusivity charity h)

/-- II-II.26.1, s. c.. The opposing authority takes the Latin wording of Song 2 about the king’s ordering of charity in the speaker as an instance of order. -/
theorem the_song_of_songs_supplies_a_speaker_in_whom_charity_is_ordered
    {P : Type}
    (kingOrdersLoveIn hasOrderedCharity : P → Prop)
    (speaker : P)
    (song : kingOrdersLoveIn speaker)
    (reception : ∀ p, kingOrdersLoveIn p → hasOrderedCharity p) :
    ∃ p, hasOrderedCharity p := ⟨speaker, reception speaker song⟩

/-- II-II.26.1, ad 1. For an agent pursuing a good the end has the role of a principle. Aquinas applies this point to charity under the description of aiming at the ultimate end as such. -/
theorem charitys_relation_to_the_last_end_supplies_a_first_principle_in_the_order_of_action
    {H E : Type}
    (aimsAt relatedToPrinciple : H → E → Prop)
    (ultimate : E → Prop)
    (charity : H)
    (endGood : E)
    (endOfLove : aimsAt charity endGood)
    (lastEnd : ultimate endGood)
    (practicalOrder : ∀ h e, aimsAt h e → ultimate e → relatedToPrinciple h e) :
    ∃ e, ultimate e ∧ relatedToPrinciple charity e := ⟨endGood, lastEnd, practicalOrder charity endGood endOfLove lastEnd⟩

/-- II-II.26.1, ad 2. The reply distinguishes cognition from appetition and qualifies the objection’s claim about faith. It reuses the first question’s result for faith primarily about God and secondarily about things referred to God. -/
theorem faith_can_order_a_creaturely_topic_to_god_while_both_topics_share_the_first_truth_as_ground
    {C G : Type}
    (believed aboutGod orderedToGod : C → Prop)
    (ground : C → G)
    (firstTruth : G)
    (primary secondary : C)
    (authority : ∀ p, believed p → ground p = firstTruth)
    (material : ∀ p, believed p → aboutGod p ∨ orderedToGod p)
    (main : believed primary)
    (other : believed secondary)
    (creature : ¬ aboutGod secondary) :
    ground primary = ground secondary ∧ orderedToGod secondary := Aquinas.ObjectOfFaith.one_ground_many_topics believed aboutGod orderedToGod ground firstTruth authority material main other creature

/-- II-II.26.1, ad 3. The reply assigns the active role to reason and the receptive role to appetite. -/
theorem reason_can_order_an_appetite_that_is_itself_the_recipient_of_order
    {F : Type}
    (orders : F → F → Prop)
    (exercisesCharity : F → Prop)
    (reason will : F)
    (direction : orders reason will)
    (seat : exercisesCharity will)
    (difference : reason ≠ will) :
    ∃ f, exercisesCharity f ∧ ∃ g, g ≠ f ∧ orders g f := ⟨will, seat, reason, difference, direction⟩

/-- II-II.26.2, arg. 1. The objection combines the visible brother in First John 4 with Aristotle on sight as a beginning of love. -/
theorem a_visibility_ranking_yields_a_ranking_of_lovability_only_if_sight_is_its_measure
    {P : Type}
    (moreVisible moreLovable : P → P → Prop)
    (neighbor god : P)
    (visibility : moreVisible neighbor god)
    (transfer : ∀ p q, moreVisible p q → moreLovable p q) :
    moreLovable neighbor god := transfer neighbor god visibility

/-- II-II.26.2, arg. 2. The objector reads Sirach 13 on loving what resembles oneself as giving a quantitative rule for the degree of love. -/
theorem greater_similarity_to_a_neighbor_leads_to_the_objections_conclusion_only_on_a_monotone_reading_of_sirach
    {P : Type}
    (resemblesMore oughtLoveMore : P → P → P → Prop)
    (human neighbor god : P)
    (comparison : resemblesMore human neighbor god)
    (quantitativeReading : ∀ a b c, resemblesMore a b c → oughtLoveMore a b c) :
    oughtLoveMore human neighbor god := quantitativeReading human neighbor god comparison

/-- II-II.26.2, arg. 3. The objection starts from the identity of the God loved in the neighbor and the God loved in himself and assumes each love takes its measure in the same way. -/
theorem the_presence_of_the_same_god_gives_equal_priority_only_if_priority_depends_solely_on_the_divine_substance_present
    {A G R : Type}
    (presentIn : A → G)
    (priority : A → R)
    (divineLove neighborLove : A)
    (samePresence : presentIn divineLove = presentIn neighborLove)
    (soleMeasure : ∀ a b, presentIn a = presentIn b → priority a = priority b) :
    priority divineLove = priority neighborLove := soleMeasure divineLove neighborLove samePresence

/-- II-II.26.2, s. c.. Aquinas reads Luke 14 conditionally of a relation drawing a disciple away from God and infers priority from the reason for giving up that attachment. -/
theorem a_conflict_of_allegiances_in_luke_gives_the_ground_for_priority_within_the_reading
    {P : Type}
    (yieldsFor prior : P → P → Prop)
    (relative god : P)
    (luke : yieldsFor relative god)
    (reasonForYielding : ∀ x y, yieldsFor x y → prior y x) :
    prior god relative := reasonForYielding relative god luke

/-- II-II.26.2, ad 1. The visible neighbor is encountered first. Aquinas gives goodness as the formal ground for priority and reads the apostolic question in terms of the route by which the lover learns. -/
theorem the_first_occasion_for_love_can_differ_from_the_greater_reason_for_love
    {P : Type}
    (encounteredBefore betterGround : P → P → Prop)
    (neighbor god : P)
    (visible : encounteredBefore neighbor god)
    (goodness : betterGround god neighbor)
    (asymmetry : ∀ x y, betterGround x y → ¬ betterGround y x) :
    ¬ (∀ x y, encounteredBefore x y → betterGround x y) := fun h => asymmetry god neighbor goodness (h neighbor god visible)

/-- II-II.26.2, ad 2. Aquinas explains neighborly likeness by the received perfection common to both and assigns explanatory priority to the source. -/
theorem two_neighbors_can_resemble_one_another_through_a_perfection_each_receives_from_one_source
    {P G : Type}
    (receives : P → P → G → Prop)
    (resemblesBy : P → P → G → Prop)
    (one other god : P)
    (good : G)
    (first : receives one god good)
    (second : receives other god good)
    (commonGift : ∀ x y s g, receives x s g → receives y s g → resemblesBy x y g) :
    ∃ g, receives one god g ∧ receives other god g ∧ resemblesBy one other g := ⟨good, first, second, commonGift one other god good first second⟩

/-- II-II.26.2, ad 3. The reply accepts that the divine substance remains undiminished and distinguishes the neighbor’s participation from God’s essential goodness. -/
theorem the_essential_possession_of_goodness_and_its_participation_supply_different_modes
    {P : Type}
    (essential participant : P → Prop)
    (god neighbor : P)
    (inGod : essential god)
    (received : participant neighbor)
    (mode : ∀ x, participant x → ¬ essential x) :
    essential god ∧ ¬ essential neighbor := ⟨inGod, mode neighbor received⟩

/-- II-II.26.3, arg. 1. The objection takes Aristotle on friendship toward others arising from friendship toward oneself and extends its stated causal order to friendship toward God. -/
theorem the_self_friendship_argument_uses_the_priority_of_a_cause_for_its_effect
    {L : Type}
    (derivesFrom higher : L → L → Prop)
    (divineLove selfLove : L)
    (aristotelianReading : derivesFrom divineLove selfLove)
    (causalPriority : ∀ x y, derivesFrom x y → higher y x) :
    higher selfLove divineLove := causalPriority divineLove selfLove aristotelianReading

/-- II-II.26.3, arg. 2. The objection makes personal good the reason for loving any other good and applies the priority of that for the sake of which one acts. -/
theorem treating_the_self_as_the_reason_for_every_loved_good_yields_the_objections_priority
    {G : Type}
    (loved : G → Prop)
    (forSakeOf prior : G → G → Prop)
    (own divine : G)
    (lovesGod : loved divine)
    (personalMeasure : ∀ g, loved g → forSakeOf g own)
    (order : ∀ x y, forSakeOf x y → prior y x) :
    prior own divine := order divine own (personalMeasure divine lovesGod)

/-- II-II.26.3, arg. 3. The objector first equates loving God with wishing to enjoy God and then equates that wish with love of oneself. -/
theorem two_identifications_of_degree_equate_love_of_god_and_self_love_in_the_objection
    {R : Type}
    (loveOfGod desireForFruition selfLove : R)
    (first : loveOfGod = desireForFruition)
    (second : desireForFruition = selfLove) :
    loveOfGod = selfLove := first.trans second

/-- II-II.26.3, s. c.. Augustine locates the right end of self-love in God. The authority and the priority principle do distinct work. -/
theorem augustines_end_of_self_love_has_priority_when_the_end_gives_the_reason_for_loving
    {P : Type}
    (lovedFor prior : P → P → Prop)
    (person god : P)
    (augustine : lovedFor person god)
    (endRule : ∀ a b, lovedFor a b → prior b a) :
    prior god person := endRule person god augustine

/-- II-II.26.3, ad 1. Aquinas restricts Aristotle’s account of the derivation of friendship to goods found in a particular mode. -/
theorem a_rule_about_particular_friends_does_not_apply_by_itself_to_the_common_source
    {P : Type}
    (particular : P → Prop)
    (arisesFromSelf : P → Prop)
    (god : P)
    (source : ¬ particular god)
    (restricted : ∀ p, particular p → arisesFromSelf p) :
    (∀ p, particular p → arisesFromSelf p) ∧ ¬ (particular god ∧ arisesFromSelf god) := ⟨restricted, fun h => source h.1⟩

/-- II-II.26.3, ad 2. The reply distinguishes being suitable for the part from being ordered as an instrument to the part. -/
theorem a_parts_good_can_be_ordered_to_the_common_good_that_benefits_it
    {G : Type}
    (benefits orderedTo : G → G → Prop)
    (common individual : G)
    (suitability : benefits common individual)
    (endOfPart : orderedTo individual common)
    (asymmetry : ∀ x y, orderedTo x y → ¬ orderedTo y x) :
    benefits common individual ∧ ¬ orderedTo common individual := ⟨suitability, asymmetry individual common endOfPart⟩

/-- II-II.26.3, ad 3. Aquinas distinguishes the good one wishes to enjoy from divine goodness in itself and takes the latter to exceed our capacity for enjoyment. -/
theorem wishing_to_enjoy_the_divine_good_and_loving_that_good_as_a_friend_have_distinct_measures
    {G : Type}
    (greater : G → G → Prop)
    (divineGood enjoyedShare : G)
    (loveOfFriendship loveOfDesire : G → Prop)
    (friendship : loveOfFriendship divineGood)
    (desire : loveOfDesire enjoyedShare)
    (excess : greater divineGood enjoyedShare) :
    ∃ a b, loveOfFriendship a ∧ loveOfDesire b ∧ greater a b := ⟨divineGood, enjoyedShare, friendship, desire, excess⟩

end Aquinas.SourceAndMeasureOfPriorityDisputed
