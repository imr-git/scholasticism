theory Mercy_Fellowship_And_Kinds_Of_Love_Disputed
  imports Nature_Fault_And_Goodwill_Disputed
begin

lemma the_objection_from_first_john_reads_a_deed_as_required_for_every_individual_recipient:
  fixes loved receivesSign :: "'p \<Rightarrow> bool"
    and enemy :: "'p"
  assumes "loved enemy"
    "\<forall> p. loved p \<longrightarrow> receivesSign p"
  shows "receivesSign enemy"
  using assms by blast

lemma parallel_imperatives_in_matthew_yield_an_obligation_of_beneficence_if_both_have_the_same_scope:
  fixes opposed mustLove mustBenefit :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. opposed p \<longrightarrow> mustLove p"
    "\<forall> p. mustLove p \<longrightarrow> mustBenefit p"
  shows "\<forall> p. opposed p \<longrightarrow> mustBenefit p"
  using assms by blast

lemma an_active_love_of_each_neighbor_yields_a_deed_for_an_enemy_on_the_objectors_reading_of_gregory:
  fixes neighbor loved :: "'p \<Rightarrow> bool"
    and effectFor :: "'a \<Rightarrow> 'p \<Rightarrow> bool"
    and enemy :: "'p"
  assumes "neighbor enemy"
    "\<forall> p. neighbor p \<longrightarrow> loved p"
    "\<forall> p. loved p \<longrightarrow> (\<exists> a. effectFor a p)"
  shows "\<exists> a. effectFor a enemy"
  using assms by blast

lemma the_gloss_places_an_extraordinary_benefit_to_an_enemy_among_acts_of_perfect_charity:
  fixes exceedsCommonPrecept universallyRequired :: "'a \<Rightarrow> bool"
    and particularBenefit :: "'a"
  assumes "exceedsCommonPrecept particularBenefit"
    "\<forall> a. exceedsCommonPrecept a \<longrightarrow> \<not> universallyRequired a"
  shows "\<not> universallyRequired particularBenefit"
  using assms by blast

lemma including_an_enemy_in_common_benefits_is_consistent_with_having_no_extraordinary_private_gift_for_them:
  fixes eligible enemy receivesCommon receivesSpecial :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "eligible person"
    "enemy person"
    "\<forall> p. eligible p \<longrightarrow> receivesCommon p"
    "\<not> receivesSpecial person"
  shows "enemy person \<and> receivesCommon person \<and> \<not> receivesSpecial person"
proof -
  have included: "enemy person \<and> receivesCommon person"
    using assms(1-3) by (rule common_benefits_must_reach_an_enemy_when_the_general_rule_applies)
  from included assms(4) show ?thesis by blast
qed

lemma two_exclusions_from_augustines_division_entail_exclusion_only_under_the_objectors_restricted_reading_of_neighbor:
  fixes isGod sameSpecies loved :: "'p \<Rightarrow> bool"
    and angel :: "'p"
  assumes "\<not> isGod angel"
    "\<not> sameSpecies angel"
    "\<forall> p. loved p \<longrightarrow> isGod p \<or> sameSpecies p"
  shows "\<not> loved angel"
  using assms by blast

lemma the_genus_argument_needs_the_principle_that_love_reaches_nearer_sensible_relatives_first:
  fixes nearerInGenus :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and loved :: "'p \<Rightarrow> bool"
    and beast angel :: "'p"
  assumes "nearerInGenus beast angel"
    "\<not> loved beast"
    "\<forall> a b. nearerInGenus a b \<longrightarrow> loved b \<longrightarrow> loved a"
  shows "\<not> loved angel"
  using assms by blast

lemma aristotles_common_life_excludes_angelic_friendship_only_if_common_life_requires_visible_company:
  fixes visiblyTogether friends :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and human angel :: "'p"
  assumes "\<not> visiblyTogether human angel"
    "\<forall> p q. friends p q \<longrightarrow> visiblyTogether p q"
  shows "\<not> friends human angel"
  using assms by blast

lemma augustines_recipient_or_giver_of_mercy_test_reaches_a_neighbor_who_has_helped_us:
  fixes givesMercy :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and neighborOf owedLove :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and angel human :: "'p"
  assumes "givesMercy angel human"
    "\<forall> p q. givesMercy q p \<longrightarrow> neighborOf p q"
    "\<forall> p q. neighborOf p q \<longrightarrow> owedLove p q"
  shows "owedLove human angel"
  using assms by blast

lemma common_goods_of_eternal_life_can_make_neighbors_across_a_species_difference:
  fixes sameSpecies sharesBenefits neighborOf :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and human angel :: "'p"
  assumes "\<not> sameSpecies human angel"
    "sharesBenefits human angel"
    "\<forall> p q. sharesBenefits p q \<longrightarrow> neighborOf p q"
  shows "\<not> (\<forall> p q. neighborOf p q \<longrightarrow> sameSpecies p q)"
  using assms by blast

lemma shared_sensation_and_shared_rational_life_are_distinct_tests_for_angelic_fellowship:
  fixes sharesSensation sharesIntellect :: "'p \<Rightarrow> bool"
    and beast angel :: "'p"
  assumes "sharesSensation beast \<and> \<not> sharesIntellect beast"
    "sharesIntellect angel \<and> \<not> sharesSensation angel"
  shows "(\<exists> p. sharesSensation p \<and> \<not> sharesIntellect p) \<and> (\<exists> p. sharesIntellect p \<and> \<not> sharesSensation p)"
  using assms by blast

lemma interior_fellowship_may_persist_without_sensible_conversation:
  fixes exteriorCompany mentalFellowship perfectFellowship :: "'s \<Rightarrow> bool"
    and now homeland :: "'s"
  assumes "\<not> exteriorCompany now \<and> mentalFellowship now"
    "\<not> perfectFellowship now"
    "perfectFellowship homeland"
  shows "(\<exists> s. mentalFellowship s \<and> \<not> exteriorCompany s) \<and> now \<noteq> homeland"
  using assms by blast

lemma the_objection_from_dionysius_counts_intact_rational_nature_as_sufficient_for_angelic_neighborhood:
  fixes retainsUnderstanding rationalNeighbor owedLove :: "'p \<Rightarrow> bool"
    and spirit :: "'p"
  assumes "retainsUnderstanding spirit"
    "\<forall> p. retainsUnderstanding p \<longrightarrow> rationalNeighbor p"
    "\<forall> p. rationalNeighbor p \<longrightarrow> owedLove p"
  shows "owedLove spirit"
  using assms by blast

lemma the_transfer_from_human_sinners_to_fallen_spirits_requires_the_same_ground_of_love_in_both:
  fixes sameRelevantGround :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and loved :: "'p \<Rightarrow> bool"
    and human spirit :: "'p"
  assumes "loved human"
    "sameRelevantGround human spirit"
    "\<forall> p q. sameRelevantGround p q \<longrightarrow> loved p \<longrightarrow> loved q"
  shows "loved spirit"
  using assms by blast

lemma the_objection_from_a_crown_counts_the_occasion_of_spiritual_gain_as_its_benefactor:
  fixes occasionsBenefit benefactor owedLove :: "'p \<Rightarrow> bool"
    and tempter :: "'p"
  assumes "occasionsBenefit tempter"
    "\<forall> p. occasionsBenefit p \<longrightarrow> benefactor p"
    "\<forall> p. benefactor p \<longrightarrow> owedLove p"
  shows "owedLove tempter"
  using assms by blast

lemma isaiahs_broken_covenant_counts_against_an_amity_requiring_a_standing_peace_with_hell:
  fixes standingPeace amity :: "'p \<Rightarrow> bool"
    and spirit :: "'p"
  assumes "\<not> standingPeace spirit"
    "\<forall> p. amity p \<longrightarrow> standingPeace p"
  shows "\<not> amity spirit"
  using assms by blast

lemma shared_rational_nature_cannot_alone_ensure_friendship_in_beatitude_when_participation_is_impossible:
  fixes rationalNature canShareBeatitude friendshipInBeatitude :: "'p \<Rightarrow> bool"
    and spirit :: "'p"
  assumes "rationalNature spirit"
    "\<not> canShareBeatitude spirit"
    "\<forall> p. friendshipInBeatitude p \<longrightarrow> canShareBeatitude p"
  shows "\<exists> p. rationalNature p \<and> \<not> friendshipInBeatitude p"
  using assms by blast

lemma one_possible_and_one_impossible_participation_defeat_the_proposed_parity_between_the_two_cases:
  fixes canReachBeatitude :: "'p \<Rightarrow> bool"
    and livingSinner condemned :: "'p"
  assumes "canReachBeatitude livingSinner"
    "\<not> canReachBeatitude condemned"
  shows "\<not> (canReachBeatitude livingSinner \<longleftrightarrow> canReachBeatitude condemned)"
  using assms by blast

lemma turning_anothers_ill_intent_to_good_distinguishes_the_director_of_the_good_from_its_unwilling_occasion:
  fixes intendsOurGood occasionsBenefit :: "'p \<Rightarrow> bool"
    and governor tempter :: "'p"
  assumes "intendsOurGood governor"
    "\<not> intendsOurGood tempter"
    "occasionsBenefit tempter"
  shows "governor \<noteq> tempter \<and> \<not> (\<forall> p. occasionsBenefit p \<longrightarrow> intendsOurGood p)"
  using assms by blast

lemma augustines_dependence_of_self_love_on_divine_love_by_itself_gives_a_necessary_condition:
  fixes selfLove divineLove :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. \<not> divineLove p \<longrightarrow> \<not> selfLove p"
  shows "\<forall> p. selfLove p \<longrightarrow> \<not> \<not> divineLove p"
  using assms by blast

lemma a_partition_into_disjoint_wholes_would_register_the_body_and_the_whole_person_improperly:
  fixes partOf disjointItems :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and body person :: "'p"
  assumes "partOf body person"
    "\<forall> a b. partOf a b \<longrightarrow> \<not> disjointItems a b"
  shows "\<not> disjointItems body person"
  using assms by blast

lemma a_rule_assigning_each_body_a_distinct_place_would_require_another_place_for_the_neighbors_body:
  fixes owns :: "'p \<Rightarrow> 'b \<Rightarrow> bool"
    and requiresSeparateEntry :: "'b \<Rightarrow> bool"
    and neighbor :: "'p"
    and neighborsBody :: "'b"
  assumes "owns neighbor neighborsBody"
    "\<forall> p b. owns p b \<longrightarrow> requiresSeparateEntry b"
  shows "requiresSeparateEntry neighborsBody"
  using assms by blast

lemma augustines_four_positions_cover_each_recipient_assigned_one_of_his_four_relations:
  fixes loved above self alongside below :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. loved p \<longrightarrow> above p \<or> self p \<or> alongside p \<or> below p"
  shows "\<forall> p. \<not> above p \<longrightarrow> \<not> self p \<longrightarrow> \<not> alongside p \<longrightarrow> \<not> below p \<longrightarrow> \<not> loved p"
  using assms by blast

lemma a_causal_dependence_between_two_loves_is_consistent_with_distinct_grounds_of_lovability:
  fixes ground :: "'a \<Rightarrow> 'g"
    and divineLove selfLove :: "'a"
    and enables :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "enables divineLove selfLove"
    "ground divineLove \<noteq> ground selfLove"
  shows "enables divineLove selfLove \<and> divineLove \<noteq> selfLove"
  using assms by blast

lemma direct_reception_by_the_rational_subject_and_overflow_into_the_body_give_two_modes_of_participation:
  fixes direct receivesOverflow :: "'s \<Rightarrow> bool"
    and mind body :: "'s"
  assumes "direct mind"
    "receivesOverflow body"
    "\<not> direct body"
  shows "mind \<noteq> body \<and> (\<exists> s. receivesOverflow s \<and> \<not> direct s)"
  using assms by blast

lemma concern_for_the_neighbors_soul_and_body_has_one_ground_in_fellowship:
  fixes ground :: "'a \<Rightarrow> 'g"
    and soulCare bodilyCare :: "'a"
    and fellowship :: "'g"
  assumes "ground soulCare = fellowship"
    "ground bodilyCare = fellowship"
  shows "ground soulCare = ground bodilyCare"
  using assms by simp

end
