import Scholasticism.Aquinas.NatureFaultAndGoodwillDisputed

namespace Aquinas.MercyFellowshipAndKindsOfLoveDisputed

/-- II-II.25.9, arg. 1. The objector reads First John 3 on loving in deed and truth and applies that reading to an enemy who is loved. -/
theorem the_objection_from_first_john_reads_a_deed_as_required_for_every_individual_recipient
    {P : Type}
    (loved receivesSign : P → Prop)
    (enemy : P)
    (commandOfLove : loved enemy)
    (readingOfDeed : ∀ p, loved p → receivesSign p) :
    receivesSign enemy := readingOfDeed enemy commandOfLove

/-- II-II.25.9, arg. 2. The objection takes the pairing of love and doing good in Matthew 5 to give the two precepts the same extent. -/
theorem parallel_imperatives_in_matthew_yield_an_obligation_of_beneficence_if_both_have_the_same_scope
    {P : Type}
    (opposed mustLove mustBenefit : P → Prop)
    (firstCommand : ∀ p, opposed p → mustLove p)
    (parallelScope : ∀ p, mustLove p → mustBenefit p) :
    ∀ p, opposed p → mustBenefit p := fun p h => parallelScope p (firstCommand p h)

/-- II-II.25.9, arg. 3. Gregory says love of God works. The objection transfers the maxim to the love directed to each neighbor and takes its effects individually. -/
theorem an_active_love_of_each_neighbor_yields_a_deed_for_an_enemy_on_the_objectors_reading_of_gregory
    {P A : Type}
    (neighbor loved : P → Prop)
    (effectFor : A → P → Prop)
    (enemy : P)
    (inclusion : neighbor enemy)
    (generalLove : ∀ p, neighbor p → loved p)
    (activeReading : ∀ p, loved p → ∃ a, effectFor a p) :
    ∃ a, effectFor a enemy := activeReading enemy (generalLove enemy inclusion)

/-- II-II.25.9, s. c.. The Gloss on Matthew calls this benefit a height of perfection. Its inference uses the distinction between a perfecting act and a universal precept. -/
theorem the_gloss_places_an_extraordinary_benefit_to_an_enemy_among_acts_of_perfect_charity
    {A : Type}
    (exceedsCommonPrecept universallyRequired : A → Prop)
    (particularBenefit : A)
    (gloss : exceedsCommonPrecept particularBenefit)
    (scope : ∀ a, exceedsCommonPrecept a → ¬ universallyRequired a) :
    ¬ universallyRequired particularBenefit := scope particularBenefit gloss

/-- II-II.25.9, ad arg.. Aquinas refers all three objections to the answer. General provision reaches the enemy even in a case where there is no special gift. Urgent need is a further case in the text. -/
theorem including_an_enemy_in_common_benefits_is_consistent_with_having_no_extraordinary_private_gift_for_them
    {P : Type}
    (eligible enemy receivesCommon receivesSpecial : P → Prop)
    (person : P)
    (membership : eligible person)
    (hostility : enemy person)
    (common : ∀ p, eligible p → receivesCommon p)
    (ordinaryCase : ¬ receivesSpecial person) :
    enemy person ∧ receivesCommon person ∧ ¬ receivesSpecial person := by
  obtain ⟨opposed, included⟩ := Aquinas.CharityAndItsObjects.common_benefits_must_reach_an_enemy_when_the_general_rule_applies eligible enemy receivesCommon person membership hostility common
  exact ⟨opposed, included, ordinaryCase⟩

/-- II-II.25.10, arg. 1. The objection restricts neighbors to those of the same species and excludes a created spirit from being God. -/
theorem two_exclusions_from_augustines_division_entail_exclusion_only_under_the_objectors_restricted_reading_of_neighbor
    {P : Type}
    (isGod sameSpecies loved : P → Prop)
    (angel : P)
    (creature : ¬ isGod angel)
    (differentSpecies : ¬ sameSpecies angel)
    (reading : ∀ p, loved p → isGod p ∨ sameSpecies p) :
    ¬ loved angel := fun h => (reading angel h).elim creature differentSpecies

/-- II-II.25.10, arg. 2. The objector ranks animals as nearer to humans in genus and assumes exclusion of the nearer excludes the farther. -/
theorem the_genus_argument_needs_the_principle_that_love_reaches_nearer_sensible_relatives_first
    {P : Type}
    (nearerInGenus : P → P → Prop)
    (loved : P → Prop)
    (beast angel : P)
    (genus : nearerInGenus beast angel)
    (exclusion : ¬ loved beast)
    (monotonicity : ∀ a b, nearerInGenus a b → loved b → loved a) :
    ¬ loved angel := fun h => exclusion (monotonicity beast angel genus h)

/-- II-II.25.10, arg. 3. The objection reads living together as requiring external conversation and sight. -/
theorem aristotles_common_life_excludes_angelic_friendship_only_if_common_life_requires_visible_company
    {P : Type}
    (visiblyTogether friends : P → P → Prop)
    (human angel : P)
    (unseen : ¬ visiblyTogether human angel)
    (interpretation : ∀ p q, friends p q → visiblyTogether p q) :
    ¬ friends human angel := fun h => unseen (interpretation human angel h)

/-- II-II.25.10, s. c.. Augustine includes those from whom we receive a merciful service in the scope of the command. The text supplies angelic aid as the instance. -/
theorem augustines_recipient_or_giver_of_mercy_test_reaches_a_neighbor_who_has_helped_us
    {P : Type}
    (givesMercy : P → P → Prop)
    (neighborOf owedLove : P → P → Prop)
    (angel human : P)
    (ministration : givesMercy angel human)
    (augustine : ∀ p q, givesMercy q p → neighborOf p q)
    (precept : ∀ p q, neighborOf p q → owedLove p q) :
    owedLove human angel := precept human angel (augustine human angel ministration)

/-- II-II.25.10, ad 1. Aquinas gives a second ground for calling someone a neighbor, namely communication in the benefits of eternal life. -/
theorem common_goods_of_eternal_life_can_make_neighbors_across_a_species_difference
    {P : Type}
    (sameSpecies sharesBenefits neighborOf : P → P → Prop)
    (human angel : P)
    (difference : ¬ sameSpecies human angel)
    (commonLife : sharesBenefits human angel)
    (proximity : ∀ p q, sharesBenefits p q → neighborOf p q) :
    ¬ (∀ p q, neighborOf p q → sameSpecies p q) := fun bounded => difference (bounded human angel (proximity human angel commonLife))

/-- II-II.25.10, ad 2. Participation in the final good is assigned to rational life. The animal and the angel distinguish this relation from sharing the sensitive genus. -/
theorem shared_sensation_and_shared_rational_life_are_distinct_tests_for_angelic_fellowship
    {P : Type}
    (sharesSensation sharesIntellect : P → Prop)
    (beast angel : P)
    (animalCase : sharesSensation beast ∧ ¬ sharesIntellect beast)
    (angelicCase : sharesIntellect angel ∧ ¬ sharesSensation angel) :
    (∃ p, sharesSensation p ∧ ¬ sharesIntellect p) ∧ ∃ p, sharesIntellect p ∧ ¬ sharesSensation p := ⟨⟨beast, animalCase⟩, angel, angelicCase⟩

/-- II-II.25.10, ad 3. Aquinas distinguishes the outward company lacking in this life from the interior company he describes as imperfect now and perfect in the homeland. -/
theorem interior_fellowship_may_persist_without_sensible_conversation
    {S : Type}
    (exteriorCompany mentalFellowship perfectFellowship : S → Prop)
    (now homeland : S)
    (present : ¬ exteriorCompany now ∧ mentalFellowship now)
    (distinction : ¬ perfectFellowship now)
    (fulfillment : perfectFellowship homeland) :
    (∃ s, mentalFellowship s ∧ ¬ exteriorCompany s) ∧ now ≠ homeland := ⟨⟨now, present.2, present.1⟩, fun e => distinction (e ▸ fulfillment)⟩

/-- II-II.25.11, arg. 1. The objection cites Dionysius on the remaining natural gifts of existence, life and understanding and transfers an inference about rational fellowship. -/
theorem the_objection_from_dionysius_counts_intact_rational_nature_as_sufficient_for_angelic_neighborhood
    {P : Type}
    (retainsUnderstanding rationalNeighbor owedLove : P → Prop)
    (spirit : P)
    (dionysius : retainsUnderstanding spirit)
    (ground : ∀ p, retainsUnderstanding p → rationalNeighbor p)
    (obligation : ∀ p, rationalNeighbor p → owedLove p) :
    owedLove spirit := obligation spirit (ground spirit dionysius)

/-- II-II.25.11, arg. 2. The objector identifies the difference between just and sinful persons with that between blessed and fallen spirits for the purposes of this inference. -/
theorem the_transfer_from_human_sinners_to_fallen_spirits_requires_the_same_ground_of_love_in_both
    {P : Type}
    (sameRelevantGround : P → P → Prop)
    (loved : P → Prop)
    (human spirit : P)
    (humanCase : loved human)
    (analogy : sameRelevantGround human spirit)
    (transfer : ∀ p q, sameRelevantGround p q → loved p → loved q) :
    loved spirit := transfer human spirit analogy humanCase

/-- II-II.25.11, arg. 3. The objection appeals to Augustine on temptation as an occasion for a crown and applies the test of receiving mercy to the tempter. -/
theorem the_objection_from_a_crown_counts_the_occasion_of_spiritual_gain_as_its_benefactor
    {P : Type}
    (occasionsBenefit benefactor owedLove : P → Prop)
    (tempter : P)
    (occasion : occasionsBenefit tempter)
    (attribution : ∀ p, occasionsBenefit p → benefactor p)
    (augustine : ∀ p, benefactor p → owedLove p) :
    owedLove tempter := augustine tempter (attribution tempter occasion)

/-- II-II.25.11, s. c.. The opposing authority reads Isaiah 28 as dissolving a pact with hell and takes charity in the relevant sense as a perfection of peace. -/
theorem isaiahs_broken_covenant_counts_against_an_amity_requiring_a_standing_peace_with_hell
    {P : Type}
    (standingPeace amity : P → Prop)
    (spirit : P)
    (isaiah : ¬ standingPeace spirit)
    (covenant : ∀ p, amity p → standingPeace p) :
    ¬ amity spirit := fun h => isaiah (covenant spirit h)

/-- II-II.25.11, ad 1. Aquinas distinguishes a shared intellectual nature from the possibility of sharing the divine good and says the latter condition fails for fallen spirits. -/
theorem shared_rational_nature_cannot_alone_ensure_friendship_in_beatitude_when_participation_is_impossible
    {P : Type}
    (rationalNature canShareBeatitude friendshipInBeatitude : P → Prop)
    (spirit : P)
    (intellect : rationalNature spirit)
    (exclusion : ¬ canShareBeatitude spirit)
    (commonEnd : ∀ p, friendshipInBeatitude p → canShareBeatitude p) :
    ∃ p, rationalNature p ∧ ¬ friendshipInBeatitude p := ⟨spirit, intellect, fun h => exclusion (commonEnd spirit h)⟩

/-- II-II.25.11, ad 2. Aquinas grants the possibility of conversion in this life. He invokes final exclusion when he denies that the same inference applies to the damned. -/
theorem one_possible_and_one_impossible_participation_defeat_the_proposed_parity_between_the_two_cases
    {P : Type}
    (canReachBeatitude : P → Prop)
    (livingSinner condemned : P)
    (openEnd : canReachBeatitude livingSinner)
    (closedEnd : ¬ canReachBeatitude condemned) :
    ¬ (canReachBeatitude livingSinner ↔ canReachBeatitude condemned) := fun equivalence => closedEnd (equivalence.mp openEnd)

/-- II-II.25.11, ad 3. Aquinas attributes the ordering toward our good to divine providence and distinguishes it from the tempter’s intention. -/
theorem turning_anothers_ill_intent_to_good_distinguishes_the_director_of_the_good_from_its_unwilling_occasion
    {P : Type}
    (intendsOurGood occasionsBenefit : P → Prop)
    (governor tempter : P)
    (providence : intendsOurGood governor)
    (malice : ¬ intendsOurGood tempter)
    (occasion : occasionsBenefit tempter) :
    governor ≠ tempter ∧ ¬ (∀ p, occasionsBenefit p → intendsOurGood p) := ⟨fun e => malice (e ▸ providence), fun h => malice (h tempter occasion)⟩

/-- II-II.25.12, arg. 1. The objection reads Augustine on the absence of self-love when love of God is absent and uses this dependence to question counting the objects separately. -/
theorem augustines_dependence_of_self_love_on_divine_love_by_itself_gives_a_necessary_condition
    {P : Type}
    (selfLove divineLove : P → Prop)
    (augustine : ∀ p, ¬ divineLove p → ¬ selfLove p) :
    ∀ p, selfLove p → ¬ ¬ divineLove p := fun p hs hn => augustine p hn hs

/-- II-II.25.12, arg. 2. The objection takes the enumeration for a division that must exclude overlap between a part and its whole. -/
theorem a_partition_into_disjoint_wholes_would_register_the_body_and_the_whole_person_improperly
    {P : Type}
    (partOf disjointItems : P → P → Prop)
    (body person : P)
    (composition : partOf body person)
    (partition : ∀ a b, partOf a b → ¬ disjointItems a b) :
    ¬ disjointItems body person := partition body person composition

/-- II-II.25.12, arg. 3. The objection extends the rationale for the special bodily entry symmetrically from oneself to one’s neighbor. -/
theorem a_rule_assigning_each_body_a_distinct_place_would_require_another_place_for_the_neighbors_body
    {P B : Type}
    (owns : P → B → Prop)
    (requiresSeparateEntry : B → Prop)
    (neighbor : P)
    (neighborsBody : B)
    (bodilyLife : owns neighbor neighborsBody)
    (uniformDivision : ∀ p b, owns p b → requiresSeparateEntry b) :
    requiresSeparateEntry neighborsBody := uniformDivision neighbor neighborsBody bodilyLife

/-- II-II.25.12, s. c.. Augustine enumerates the one above, oneself, the one beside, and the body below. The proof expresses the exhaustiveness claimed for his scheme. -/
theorem augustines_four_positions_cover_each_recipient_assigned_one_of_his_four_relations
    {P : Type}
    (loved above self alongside below : P → Prop)
    (augustine : ∀ p, loved p → above p ∨ self p ∨ alongside p ∨ below p) :
    ∀ p, ¬ above p → ¬ self p → ¬ alongside p → ¬ below p → ¬ loved p := fun p ha hs hc hb h => (augustine p h).elim ha (fun rest => rest.elim hs (fun last => last.elim hc hb))

/-- II-II.25.12, ad 1. The reply accepts Augustine’s dependence while distinguishing the lover’s relation to God and to self. -/
theorem a_causal_dependence_between_two_loves_is_consistent_with_distinct_grounds_of_lovability
    {A G : Type}
    (ground : A → G)
    (divineLove selfLove : A)
    (enables : A → A → Prop)
    (dependence : enables divineLove selfLove)
    (distinction : ground divineLove ≠ ground selfLove) :
    enables divineLove selfLove ∧ divineLove ≠ selfLove := ⟨dependence, fun e => distinction (congrArg ground e)⟩

/-- II-II.25.12, ad 2. Aquinas distinguishes the subject of charity, which can receive beatitude, from the body as receiving a consequent benefit. -/
theorem direct_reception_by_the_rational_subject_and_overflow_into_the_body_give_two_modes_of_participation
    {S : Type}
    (direct receivesOverflow : S → Prop)
    (mind body : S)
    (subject : direct mind)
    (consequence : receivesOverflow body)
    (bodilyMode : ¬ direct body) :
    mind ≠ body ∧ ∃ s, receivesOverflow s ∧ ¬ direct s := ⟨fun e => bodilyMode (e ▸ subject), body, consequence, bodilyMode⟩

/-- II-II.25.12, ad 3. Aquinas counts a single ground for the neighbor because concern for both aspects refers to the same fellowship in beatitude. -/
theorem concern_for_the_neighbors_soul_and_body_has_one_ground_in_fellowship
    {A G : Type}
    (ground : A → G)
    (soulCare bodilyCare : A)
    (fellowship : G)
    (spiritual : ground soulCare = fellowship)
    (bodily : ground bodilyCare = fellowship) :
    ground soulCare = ground bodilyCare := spiritual.trans bodily.symm

end Aquinas.MercyFellowshipAndKindsOfLoveDisputed
