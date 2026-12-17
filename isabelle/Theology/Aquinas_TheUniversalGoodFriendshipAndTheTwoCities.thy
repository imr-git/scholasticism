theory Aquinas_TheUniversalGoodFriendshipAndTheTwoCities
  imports Aquinas_SharedAngelicNatureAndTheComparisonWithSelfLove Charity_And_Hatred
begin

lemma an_order_of_affection_based_solely_on_likeness_of_nature_would_put_the_angel_and_its_neighbor_before_god:
  fixes self neighbor god :: "'person"
    and likeness affection :: "'person \<Rightarrow> nat"
  assumes "likeness god < likeness self \<and> likeness god < likeness neighbor"
    "\<forall> x y. likeness x < likeness y \<longrightarrow> affection x < affection y"
  shows "affection god < affection self \<and> affection god < affection neighbor"
  using assms by blast

lemma if_every_beneficial_object_is_loved_for_the_lovers_sake_then_the_end_priority_rule_ranks_the_lover_first:
  fixes angel god :: "'person"
    and beneficial soughtFor preferred :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "beneficial god angel"
    "\<forall> x y. beneficial x y \<longrightarrow> soughtFor x y"
    "\<forall> x y. soughtFor x y \<longrightarrow> preferred y x"
    "\<forall> x y. preferred x y \<longrightarrow> \<not> preferred y x"
  shows "preferred angel god \<and> \<not> preferred god angel"
  using assms by blast

lemma preserving_oneself_excludes_any_preferred_external_good_only_under_the_objectors_exclusivity_premise:
  fixes angel god :: "'person"
    and selfPreserving :: "'person \<Rightarrow> bool"
    and ranksAboveSelf :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "selfPreserving angel"
    "\<forall> a x. ranksAboveSelf a x \<longrightarrow> \<not> selfPreserving a"
  shows "selfPreserving angel \<and> \<not> ranksAboveSelf angel god"
  using assms by blast

lemma the_gift_of_charity_would_exclude_any_natural_preference_for_god_only_if_every_such_preference_were_an_act_of_the_gift:
  fixes preference fromGift fromNature :: "'kind \<Rightarrow> bool"
  assumes "\<forall> act. preference act \<longrightarrow> fromGift act"
    "\<forall> act. fromGift act \<longrightarrow> \<not> fromNature act"
  shows "\<not> (\<exists> act. preference act \<and> fromNature act)"
  using assms by blast

lemma a_city_marked_by_contempt_of_god_counts_against_a_natural_preference_only_if_its_absence_is_in_the_same_respect:
  fixes earthly :: "'person"
    and hasNature prefers :: "'person \<Rightarrow> bool"
  assumes "hasNature earthly"
    "\<not> prefers earthly"
  shows "\<not> (\<forall> x. hasNature x \<longrightarrow> prefers x) \<and> (\<exists> x. hasNature x \<and> \<not> prefers x)"
  using assms by blast

lemma the_moral_precept_of_loving_god_belongs_to_natural_law_while_its_application_to_an_angel_requires_the_order_of_natural_inclination:
  fixes angel :: "'person"
    and loveCommand :: "'kind"
    and moral inNaturalLaw :: "'kind \<Rightarrow> bool"
    and intellectual :: "'person \<Rightarrow> bool"
    and inclines :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "moral loveCommand"
    "\<forall> c. moral c \<longrightarrow> inNaturalLaw c"
    "intellectual angel"
    "\<forall> x c. intellectual x \<longrightarrow> inNaturalLaw c \<longrightarrow> inclines x c"
  shows "inNaturalLaw loveCommand \<and> inclines angel loveCommand"
  using assms by blast

lemma the_greater_good_wished_to_god_is_compatible_as_such_with_more_intense_affection_for_oneself_in_the_view_under_examination:
  fixes angel god :: "'person"
    and goodWished strength :: "'person \<Rightarrow> nat"
  assumes "goodWished angel < goodWished god"
    "strength god < strength angel"
  shows "(goodWished angel < goodWished god \<and> strength god < strength angel) \<and> \<not> (\<forall> x y. goodWished x < goodWished y \<longrightarrow> strength x < strength y)"
  using assms by force

lemma when_friendship_places_the_beloved_before_benefits_received_the_angels_own_derived_good_cannot_rank_before_the_divine_good:
  fixes angel god :: "'person"
    and ownGood lovedGood :: "'kind"
    and fromBeloved :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and friends :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and strength :: "'kind \<Rightarrow> nat"
  assumes "friends angel god"
    "fromBeloved ownGood god"
    "\<forall> a b k. friends a b \<longrightarrow> fromBeloved k b \<longrightarrow> strength k < strength lovedGood"
  shows "strength ownGood < strength lovedGood \<and> \<not> strength lovedGood < strength ownGood"
  using assms by force

lemma the_body_and_civic_examples_distinguish_spontaneous_care_for_a_natural_whole_from_an_act_of_political_virtue:
  fixes hand citizen :: "'person"
    and naturalPart protectsWhole naturallyOrdered undeliberated civic :: "'person \<Rightarrow> bool"
  assumes "naturalPart hand \<and> undeliberated hand"
    "\<forall> x. naturalPart x \<longrightarrow> protectsWhole x"
    "civic citizen"
    "\<forall> x. civic x \<longrightarrow> protectsWhole x"
    "\<forall> x. naturalPart x \<longrightarrow> naturallyOrdered x"
  shows "(protectsWhole hand \<and> undeliberated hand) \<and> (protectsWhole citizen \<and> (naturalPart citizen \<longrightarrow> naturallyOrdered citizen))"
  using assms by blast

lemma participation_in_the_universal_good_makes_the_private_good_an_inferior_term_of_preference_without_making_the_creature_a_part_of_god:
  fixes angel god :: "'person"
    and universal :: "'kind"
    and privateGood :: "'person \<Rightarrow> 'kind"
    and embracedBy :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and own :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and prefers :: "'person \<Rightarrow> 'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "embracedBy angel universal"
    "own universal god"
    "\<forall> a g. embracedBy a g \<longrightarrow> own g god \<longrightarrow> prefers a g (privateGood a)"
    "\<forall> a g k. prefers a g k \<longrightarrow> \<not> prefers a k g"
  shows "prefers angel universal (privateGood angel) \<and> \<not> prefers angel (privateGood angel) universal"
  using the_universal_good_precedes_private_good_in_natural_love[where a=angel and god=god and commonGood=universal and privateGood=privateGood and embracedBy=embracedBy and belongsTo=own and prefers=prefers] assms by blast

lemma the_charitable_preference_cannot_perfect_a_natural_order_which_ranks_the_same_two_goods_in_the_opposite_direction:
  fixes divine privateGood :: "'kind"
    and natural charitable :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> a b. natural a b \<longrightarrow> charitable a b"
    "charitable divine privateGood"
    "\<forall> a b. charitable a b \<longrightarrow> \<not> charitable b a"
  shows "\<not> natural privateGood divine \<and> \<not> charitable privateGood divine"
  using assms by blast

lemma the_rule_of_nearness_between_peers_and_the_rule_for_the_whole_source_of_being_do_not_rank_all_others_below_the_self:
  fixes self peer source :: "'person"
    and coordinate wholeSource :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and rank :: "'person \<Rightarrow> nat"
  assumes "coordinate self peer"
    "wholeSource source self"
    "\<forall> x y. coordinate x y \<longrightarrow> rank y < rank x"
    "\<forall> x y. wholeSource x y \<longrightarrow> rank y < rank x"
  shows "(rank peer < rank self \<and> rank self < rank source) \<and> \<not> (\<forall> x. x \<noteq> self \<longrightarrow> rank x < rank self)"
  using assms by force

lemma the_lovers_dependence_can_be_a_ground_for_love_without_making_the_benefit_to_the_lover_its_final_end:
  fixes god angel :: "'person"
    and love :: "'kind"
    and groundIn endOf :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and depends :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "depends angel god"
    "\<forall> a b. depends a b \<longrightarrow> groundIn love a"
    "endOf love god"
    "\<forall> x y. endOf love x \<longrightarrow> endOf love y \<longrightarrow> x = y"
    "god \<noteq> angel"
  shows "(groundIn love angel \<and> endOf love god) \<and> \<not> endOf love angel"
  using assms by blast

lemma the_conservation_of_a_kind_and_the_order_to_the_universal_good_extend_natural_inclination_past_private_survival:
  fixes individual species universal :: "'kind"
    and rank :: "'kind \<Rightarrow> nat"
  assumes "rank individual < rank species"
    "rank species < rank universal"
  shows "rank individual < rank universal \<and> (individual \<noteq> species \<and> species \<noteq> universal)"
  using assms by force

lemma the_source_of_all_natural_goods_and_the_giver_of_supernatural_beatitude_can_be_one_while_natural_power_is_insufficient_for_the_second_good:
  fixes god angel :: "'person"
    and naturalGood beatitude :: "'kind"
    and supplies :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and withinNature :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and natural supernatural :: "'kind \<Rightarrow> bool"
  assumes "supplies god naturalGood \<and> supplies god beatitude"
    "natural naturalGood \<and> supernatural beatitude"
    "\<forall> x g. supernatural g \<longrightarrow> \<not> withinNature x g"
  shows "(supplies god naturalGood \<and> supplies god beatitude) \<and> \<not> withinNature angel beatitude \<and> \<not> (\<forall> g. supplies god g \<longrightarrow> withinNature angel g)"
  using assms by blast

lemma one_act_of_love_reaches_the_divine_essence_seen_and_the_same_reality_as_common_good:
  fixes blessed :: "'person"
    and essence common :: "'kind"
    and sees loves :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "sees blessed essence"
    "essence = common"
    "\<forall> a. sees a common \<longrightarrow> loves a common"
  shows "(sees blessed common \<and> loves blessed essence) \<and> loves blessed common"
  using assms by metis

lemma aversion_to_an_effect_that_crosses_the_will_can_coexist_with_natural_love_for_its_author_under_the_aspect_of_common_good:
  fixes common effect :: "'kind"
    and perceivedHarmful hated apprehendedAsPureGood naturalLove :: "'kind \<Rightarrow> bool"
  assumes "perceivedHarmful effect"
    "hated effect"
    "\<forall> d. apprehendedAsPureGood d \<longrightarrow> \<not> perceivedHarmful d"
    "apprehendedAsPureGood common \<and> naturalLove common"
  shows "(hated effect \<and> naturalLove common) \<and> effect \<noteq> common"
  using hatred_under_a_perceived_effect_differs_from_hatred_of_goodness_as_good[where appearsHarmful=perceivedHarmful and hatedAsObstacle=hated and apprehendedAsPureGood=apprehendedAsPureGood and effect=effect] assms by metis

end
