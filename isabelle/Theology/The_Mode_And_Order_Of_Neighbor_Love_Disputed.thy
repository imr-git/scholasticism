theory The_Mode_And_Order_Of_Neighbor_Love_Disputed
  imports Wholehearted_Love_And_Its_Fulfillment_Disputed
begin

lemma the_objection_from_enemy_love_treats_neighbor_as_restricted_to_everyday_proximity:
  fixes enemy locallyNear mustLove :: "'p \<Rightarrow> bool"
    and distantEnemy :: "'p"
  assumes "enemy distantEnemy"
    "\<not> locallyNear distantEnemy"
    "\<forall> p. enemy p \<longrightarrow> mustLove p"
  shows "\<not> (\<forall> p. mustLove p \<longrightarrow> locallyNear p)"
  using assms by blast

lemma the_objection_from_aristotles_account_of_friendship_takes_likeness_to_self_love_as_equality_of_priority:
  fixes sourceOf prior :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and selfLove neighborLove :: "'a"
  assumes "sourceOf selfLove neighborLove"
    "\<forall> a b. sourceOf a b \<longrightarrow> prior a b"
    "\<forall> a. \<not> prior a a"
  shows "selfLove \<noteq> neighborLove"
  using assms by metis

lemma the_objection_from_natural_self_love_identifies_as_oneself_with_the_same_mode_of_origin:
  fixes naturalInSameSense comparableAsPrecept :: "'a \<Rightarrow> bool"
    and neighborLove :: "'a"
  assumes "\<not> naturalInSameSense neighborLove"
    "\<forall> a. comparableAsPrecept a \<longrightarrow> naturalInSameSense a"
  shows "\<not> comparableAsPrecept neighborLove"
  using assms by blast

lemma matthew_twenty_two_explicitly_compares_neighbor_love_to_self_love:
  fixes includesComparison governsNeighborLove :: "'c \<Rightarrow> bool"
    and second :: "'c"
  assumes "includesComparison second \<and> governsNeighborLove second"
  shows "\<exists> c. includesComparison c \<and> governsNeighborLove c"
  using assms by blast

record love_comparison =
  for_divine_end :: bool
  within_good :: bool
  for_persons_good :: bool
  love_intensity :: nat

definition similar_in_loves_mode :: "love_comparison \<Rightarrow> love_comparison \<Rightarrow> bool" where
  "similar_in_loves_mode x y \<longleftrightarrow> for_divine_end x = for_divine_end y \<and>
   within_good x = within_good y \<and> for_persons_good x = for_persons_good y"

lemma likeness_in_the_three_respects_of_neighbor_love_is_compatible_with_unequal_intensity:
  "\<exists>x y. for_divine_end x \<and> within_good x \<and> for_persons_good x \<and>
    similar_in_loves_mode x y \<and> love_intensity x \<noteq> love_intensity y"
  by (rule exI[of _ "\<lparr>for_divine_end=True, within_good=True, for_persons_good=True, love_intensity=2\<rparr>"],
      rule exI[of _ "\<lparr>for_divine_end=True, within_good=True, for_persons_good=True, love_intensity=1\<rparr>"],
      simp add: similar_in_loves_mode_def)

lemma the_objection_from_a_minimum_due_treats_the_additional_preference_for_another_as_causing_no_injury:
  fixes injures violatesPrecept :: "'a \<Rightarrow> bool"
    and preference :: "'a"
  assumes "\<not> injures preference"
    "\<forall> a. violatesPrecept a \<longrightarrow> injures a"
  shows "\<not> violatesPrecept preference"
  using assms by blast

lemma the_objection_from_scriptural_silence_requires_the_order_of_love_to_lack_every_relevant_expression_in_scripture:
  fixes underPrecept taughtByScripture :: "'c \<Rightarrow> bool"
    and orderOfLove :: "'c"
  assumes "\<forall> c. underPrecept c \<longrightarrow> taughtByScripture c"
    "\<not> taughtByScripture orderOfLove"
  shows "\<not> underPrecept orderOfLove"
  using assms by blast

lemma uniform_wording_would_exclude_ordered_claims_only_if_it_required_uniform_degree_of_love:
  fixes usesOneWord forgoesDegrees prescribesOrder :: "'c \<Rightarrow> bool"
    and command :: "'c"
  assumes "usesOneWord command"
    "\<forall> c. usesOneWord c \<longrightarrow> forgoesDegrees c"
    "\<forall> c. forgoesDegrees c \<longrightarrow> \<not> prescribesOrder c"
  shows "\<not> prescribesOrder command"
  using assms by blast

lemma jeremiahs_law_on_the_heart_and_the_song_of_songs_ordered_love_supply_distinct_premises:
  fixes effectedByGrace taughtByPrecept :: "'g \<Rightarrow> bool"
    and orderOfCharity :: "'g"
  assumes "effectedByGrace orderOfCharity"
    "\<forall> g. effectedByGrace g \<longrightarrow> taughtByPrecept g"
  shows "taughtByPrecept orderOfCharity"
  using assms by blast

lemma with_a_fixed_provision_assigning_more_than_the_second_claim_leaves_less_than_the_first_claim:
  fixes dueFirst dueSecond assignedFirst assignedSecond :: nat
  assumes "assignedFirst + assignedSecond = dueFirst + dueSecond" "dueSecond < assignedSecond"
  shows "assignedFirst < dueFirst"
  using assms by arith

lemma the_ordering_of_the_neighbors_spiritual_good_and_ones_bodily_good_supplies_one_link_in_the_scriptural_comparison:
  fixes personal derivative :: "'g \<Rightarrow> bool"
    and greaterGround :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
    and neighborsSpiritualGood bodily :: "'g"
  assumes "personal neighborsSpiritualGood"
    "derivative bodily"
    "\<forall> x y. personal x \<longrightarrow> derivative y \<longrightarrow> greaterGround x y"
  shows "greaterGround neighborsSpiritualGood bodily"
  using assms by (rule participation_in_person_has_priority_over_a_derived_bodily_good)

lemma the_same_good_willed_to_two_neighbors_does_not_erase_differences_of_nearness_under_the_command:
  fixes wishedBeatitude :: "'p \<Rightarrow> bool"
    and nearness :: "'p \<Rightarrow> 'r"
    and nearer farther :: "'p"
  assumes "wishedBeatitude nearer \<and> wishedBeatitude farther"
    "nearness nearer \<noteq> nearness farther"
  shows "\<not> (\<forall> x y. wishedBeatitude x \<longrightarrow> wishedBeatitude y \<longrightarrow> nearness x = nearness y)"
  using assms by (rule equal_goodwill_in_one_respect_allows_unequal_nearness_in_another)

end
