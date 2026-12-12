import Scholasticism.Aquinas.OfficesKinshipAndGenerationDisputed

namespace Aquinas.UnionBenefitAndGloryDisputed

/-- II-II.26.11, arg. 1. The objector interprets the departure for marriage in Genesis 2 by a general rule about sacrificing the less loved for the more loved. -/
theorem the_inference_from_leaving_parents_assumes_every_such_departure_marks_a_greater_love
    {P : Type}
    (leavesFor prefers : P → P → Prop)
    (parent spouse : P)
    (genesis : leavesFor parent spouse)
    (preference : ∀ a b, leavesFor a b → prefers b a) :
    prefers spouse parent := preference parent spouse genesis

/-- II-II.26.11, arg. 2. The objection interprets Ephesians 5 as fixing a numerical equality. It transfers the prior comparison between self and parents across the proposed equality. -/
theorem the_objection_from_ephesians_treats_as_oneself_as_an_equality_of_degree
    {P R : Type}
    (degree : P → R)
    (higher : R → R → Prop)
    (self spouse parent : P)
    (reading : degree spouse = degree self)
    (supposedOrder : higher (degree self) (degree parent)) :
    higher (degree spouse) (degree parent) := reading.symm ▸ supposedOrder

/-- II-II.26.11, arg. 3. The objection finds utility, pleasure and virtue in an upright marriage and presumes that counting reasons gives a priority over filial friendship. -/
theorem multiple_reasons_rank_a_spouse_higher_on_the_objectors_assumed_count_of_the_two_friendships
    {P : Type}
    (hasMoreReasons higher : P → P → Prop)
    (spouse parent : P)
    (aristotelianComparison : hasMoreReasons spouse parent)
    (countingRule : ∀ a b, hasMoreReasons a b → higher a b) :
    higher spouse parent := countingRule spouse parent aristotelianComparison

/-- II-II.26.11, s. c.. The opposing authority joins Ephesians 5 to the preceding comparison of a neighbor and one’s body. The objection’s inference presupposes equality of the two measures. -/
theorem ranking_the_spouse_like_ones_own_body_transfers_the_ranking_of_the_body_if_the_measures_coincide
    {P R : Type}
    (degree : P → R)
    (higher : R → R → Prop)
    (parent body spouse : P)
    (ranking : higher (degree parent) (degree body))
    (analogyAsEquality : degree spouse = degree body) :
    higher (degree parent) (degree spouse) := analogyAsEquality.symm ▸ ranking

/-- II-II.26.11, ad 1. The reply reads leaving in Genesis as changing cohabitation and conjugal union. It gives some circumstances of continuing obligation toward parents. -/
theorem forming_a_new_household_can_change_cohabitation_while_leaving_other_filial_assistance_due
    {O : Type}
    (spouseHasPriority parentHasPriority : O → Prop)
    (household assistance : O)
    (commonLife : spouseHasPriority household)
    (filialAid : parentHasPriority assistance)
    (direction : ∀ o, parentHasPriority o → ¬ spouseHasPriority o) :
    spouseHasPriority household ∧ ¬ (∀ o, spouseHasPriority o) := ⟨commonLife, fun h => direction assistance filialAid (h assistance)⟩

/-- II-II.26.11, ad 2. Aquinas reads the comparison in Ephesians as a reason drawn from the spouses’ union. A finite example exhibits the logical difference between dependence and equal measure. -/
theorem self_love_can_supply_a_reason_for_conjugal_love_without_fixing_its_degree :
    ∃ (groundedIn : Bool → Bool → Prop) (degree : Bool → Nat),
      groundedIn false true ∧ degree false ≠ degree true := by
  refine ⟨fun act source => act = false ∧ source = true,
    fun act => if act then 2 else 1, ⟨rfl, rfl⟩, ?_⟩
  decide

/-- II-II.26.11, ad 3. The reply grants several reasons for both friendships and applies the article’s distinct measures of excellence and union. -/
theorem the_reasons_for_parental_reverence_and_conjugal_intimacy_are_both_present_in_the_comparison
    {P : Type}
    (greaterReverence closerUnion : P → P → Prop)
    (parent spouse : P)
    (origin : greaterReverence parent spouse)
    (oneFlesh : closerUnion spouse parent)
    (direction : ∀ x y, closerUnion x y → ¬ closerUnion y x) :
    greaterReverence parent spouse ∧ ¬ closerUnion parent spouse := Aquinas.CharityAndOrder.reverence_for_parents_and_intimate_union_with_a_spouse_can_coexist greaterReverence closerUnion parent spouse origin oneFlesh direction

/-- II-II.26.11, ad 4. The explicitly numbered fourth reply returns to “as his flesh” in the opposing authority. The comparison supplies a reason for love. -/
theorem a_corporeal_union_can_explain_spousal_love_without_identifying_the_spouse_with_the_lovers_body
    {P O : Type}
    (unitedTo : P → P → Prop)
    (loveOnAccountOfUnion : P → P → Prop)
    (reference : P → O)
    (husband wife : P)
    (union : unitedTo husband wife)
    (reading : ∀ a b, unitedTo a b → loveOnAccountOfUnion a b)
    (separate : reference husband ≠ reference wife) :
    loveOnAccountOfUnion husband wife ∧ husband ≠ wife := ⟨reading husband wife union, fun h => separate (congrArg reference h)⟩

/-- II-II.26.12, arg. 1. Augustine describes loving first as an inducement to return love. The objector applies the principle to the benefactor’s precedence. -/
theorem the_initiative_of_the_benefactor_gives_the_recipient_a_reason_to_return_love
    {P : Type}
    (firstInLoving givesReasonToReturn : P → P → Prop)
    (donor recipient : P)
    (initiative : firstInLoving donor recipient)
    (augustine : ∀ x y, firstInLoving x y → givesReasonToReturn y x) :
    givesReasonToReturn recipient donor := augustine donor recipient initiative

/-- II-II.26.12, arg. 2. The objection compares failure to love a benefactor with cessation of love for someone formerly assisted. It uses the comparative gravity of the failures as its measure. -/
theorem a_differing_gravity_of_ingratitude_implies_a_differing_obligation_under_the_objectors_rule
    {P : Type}
    (graverFailure strongerObligation : P → P → Prop)
    (benefactor assisted : P)
    (ingratitude : graverFailure benefactor assisted)
    (measure : ∀ p q, graverFailure p q → strongerObligation p q) :
    strongerObligation benefactor assisted := measure benefactor assisted ingratitude

/-- II-II.26.12, arg. 3. The objection counts God and one’s parent as preeminent benefactors. The proof isolates the legitimate inference from the examples before a generalization. -/
theorem the_examples_of_god_and_a_parent_establish_the_existence_of_highly_ranked_benefactors
    {P : Type}
    (benefactor highlyRanked : P → Prop)
    (god parent : P)
    (divine : benefactor god ∧ highlyRanked god)
    (parental : benefactor parent ∧ highlyRanked parent)
    (distinct : god ≠ parent) :
    ∃ a b, benefactor a ∧ highlyRanked a ∧ benefactor b ∧ highlyRanked b ∧ a ≠ b := ⟨god, parent, divine.1, divine.2, parental.1, parental.2, distinct⟩

/-- II-II.26.12, s. c.. Ethics IX gives the benefactor’s stronger affection as an observation about direction of love. -/
theorem aristotles_comparison_between_giver_and_recipient_excludes_equal_attachment_in_the_observed_case
    {P R : Type}
    (intensity : P → P → R)
    (above : R → R → Prop)
    (giver recipient : P)
    (aristotle : above (intensity giver recipient) (intensity recipient giver))
    (strictness : ∀ x, ¬ above x x) :
    intensity giver recipient ≠ intensity recipient giver := fun h => strictness _ (h ▸ aristotle)

/-- II-II.26.12, ad 1. The reply grants the recipient a motive in the benefactor’s initiative and distinguishes the benefactor’s initial motion from within. -/
theorem being_prompted_to_return_a_benefit_and_initiating_one_spontaneously_can_have_different_sources
    {P : Type}
    (promptedBy spontaneouslyInitiates : P → P → Prop)
    (giver recipient : P)
    (response : promptedBy recipient giver)
    (initiative : spontaneouslyInitiates giver recipient)
    (sense : ∀ x y, spontaneouslyInitiates x y → ¬ promptedBy x y) :
    promptedBy recipient giver ∧ ¬ promptedBy giver recipient := ⟨response, sense giver recipient initiative⟩

/-- II-II.26.12, ad 2. The reply distinguishes what the beneficiary owes in gratitude from the giver’s promptness in acting. -/
theorem a_stronger_debt_can_run_in_the_opposite_direction_from_greater_spontaneity
    {D : Type}
    (moreOwed moreSpontaneous : D → D → Prop)
    (returnLove initiatingLove : D)
    (debt : moreOwed returnLove initiatingLove)
    (freedom : moreSpontaneous initiatingLove returnLove)
    (direction : ∀ x y, moreSpontaneous x y → ¬ moreSpontaneous y x) :
    ¬ (∀ x y, moreOwed x y → moreSpontaneous x y) := fun h => direction initiatingLove returnLove freedom (h returnLove initiatingLove debt)

/-- II-II.26.12, ad 3. Aquinas names God and parents as sources of outstanding benefits. A smaller favor bestowed on someone else does not entail loving that recipient above them. -/
theorem a_great_benefactor_and_a_recipient_of_a_smaller_gift_block_an_unqualified_ranking_of_recipients_and_givers
    {P : Type}
    (benefactor recipient : P → Prop)
    (prefers : P → P → Prop)
    (parent personHelped : P)
    (received : benefactor parent)
    (given : recipient personHelped)
    (magnitude : prefers parent personHelped)
    (asymmetry : ∀ x y, prefers x y → ¬ prefers y x) :
    ¬ (∀ r g, recipient r → benefactor g → prefers r g) := fun h => asymmetry parent personHelped magnitude (h personHelped parent given received)

/-- II-II.26.13, arg. 1. The objector applies Augustine’s definition of perfect charity to beatitude and measures love by the relative goods of the persons considered. -/
theorem augustines_order_of_goods_places_the_better_neighbor_first_if_goodness_is_the_sole_comparison
    {P : Type}
    (better preferredInGlory : P → P → Prop)
    (betterNeighbor self : P)
    (difference : better betterNeighbor self)
    (perfectionReading : ∀ a b, better a b → preferredInGlory a b) :
    preferredInGlory betterNeighbor self := perfectionReading betterNeighbor self difference

/-- II-II.26.13, arg. 2. The objector moves from differing goods already possessed to the wishes of a will conformed to divine judgment. -/
theorem the_blessed_will_for_the_better_person_a_greater_good_if_conformity_preserves_the_divine_allocation
    {P : Type}
    (better hasGreaterGood wishedGreaterGood : P → P → Prop)
    (one other : P)
    (difference : better one other)
    (award : ∀ x y, better x y → hasGreaterGood x y)
    (conformity : ∀ x y, hasGreaterGood x y → wishedGreaterGood x y) :
    wishedGreaterGood one other := conformity one other (award one other difference)

/-- II-II.26.13, arg. 3. The objection reads First Corinthians 15 on God being all in all as prescribing one comparison for all attachments. -/
theorem a_ranking_entirely_by_nearness_to_god_can_give_a_stranger_priority_over_a_relative
    {P : Type}
    (nearerGod preferred : P → P → Prop)
    (stranger relative : P)
    (nearness : nearerGod stranger relative)
    (reading : ∀ a b, nearerGod a b → preferred a b) :
    preferred stranger relative := reading stranger relative nearness

/-- II-II.26.13, s. c.. The opposing argument’s conclusion follows on the premise that the specific ordered disposition belongs to the nature brought to perfection in glory. -/
theorem a_natural_order_survives_if_glory_perfects_the_relevant_natural_disposition
    {D : Type}
    (naturalDisposition perfectedInGlory remains : D → Prop)
    (selfLove : D)
    (natural : naturalDisposition selfLove)
    (perfection : ∀ x, naturalDisposition x → perfectedInGlory x)
    (continuity : ∀ x, perfectedInGlory x → remains x) :
    remains selfLove := continuity selfLove (perfection selfLove natural)

/-- II-II.26.13, ad 1. Aquinas distinguishes comparisons among neighbors from the agent’s own first orientation to God. The latter supplies the sense of self-love at issue. -/
theorem the_perfection_of_charity_orders_the_blessed_persons_own_mind_to_god
    {P : Type}
    (perfectlyOrdered directsOwnMind rightlyLovesSelf : P → Prop)
    (blessed : P)
    (perfection : perfectlyOrdered blessed)
    (personalAct : ∀ p, perfectlyOrdered p → directsOwnMind p)
    (senseOfSelfLove : ∀ p, directsOwnMind p → rightlyLovesSelf p) :
    rightlyLovesSelf blessed := senseOfSelfLove blessed (personalAct blessed perfection)

/-- II-II.26.13, ad 2. The reply grants the objection as a comparison of goods wished. A case with the inverse comparison of intensities displays the limit of the argument. -/
theorem an_order_in_the_good_wished_leaves_the_order_in_intensity_open
    {P : Type}
    (greaterGood greaterIntensity : P → P → Prop)
    (better self : P)
    (award : greaterGood better self)
    (ownAct : greaterIntensity self better)
    (direction : ∀ x y, greaterIntensity x y → ¬ greaterIntensity y x) :
    ¬ (∀ x y, greaterGood x y → greaterIntensity x y) := Aquinas.PersonalParticipationAndNearnessDisputed.comparisons_from_the_object_and_from_the_lover_can_run_in_different_directions greaterGood greaterIntensity better self award ownAct direction

/-- II-II.26.13, ad 3. Aquinas proposes by impossibility that God were not the person’s good. The proof treats that condition as a dependence claim and draws no inference that it is possible. -/
theorem the_counterpossible_about_gods_goodness_for_the_person_makes_the_relation_to_the_agent_explicit
    {P : Type}
    (godIsGoodFor godIsEntireReason : P → Prop)
    (person : P)
    (actual : godIsEntireReason person)
    (counterpossibleReading : ∀ p, ¬ godIsGoodFor p → ¬ godIsEntireReason p) :
    ¬ ¬ godIsGoodFor person := fun contrary => counterpossibleReading person contrary actual

end Aquinas.UnionBenefitAndGloryDisputed
