theory Charity_And_Order
  imports Charity_And_Its_Objects
begin

lemma an_order_of_love_can_be_induced_by_relation_to_one_principle:
  fixes proximity :: "'p \<Rightarrow> 'r"
    and atLeast :: "'r \<Rightarrow> 'r \<Rightarrow> bool"
    and a b c :: "'p"
  assumes "atLeast (proximity a) (proximity b)"
    "atLeast (proximity b) (proximity c)"
    "\<forall> x y z. atLeast x y \<longrightarrow> atLeast y z \<longrightarrow> atLeast x z"
  shows "atLeast (proximity a) (proximity c)"
  using assms by blast

lemma the_source_of_beatitude_has_priority_over_a_fellow_participant:
  fixes receivesFrom lovedFor :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and prior :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and neighbor god :: "'p"
  assumes "receivesFrom neighbor god"
    "\<forall> a b. receivesFrom a b \<longrightarrow> lovedFor a b"
    "\<forall> a b. lovedFor a b \<longrightarrow> prior b a"
  shows "prior god neighbor"
  using assms by blast

lemma the_common_good_has_priority_even_for_a_participant_in_it:
  fixes groundedIn prior :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
    and ownBeatitude commonGood :: "'g"
  assumes "groundedIn ownBeatitude commonGood"
    "\<forall> x y. groundedIn x y \<longrightarrow> prior y x"
    "\<forall> x y. prior x y \<longrightarrow> \<not> prior y x"
  shows "\<not> prior ownBeatitude commonGood"
  using assms by blast

lemma rescuing_a_neighbor_does_not_warrant_rejecting_ones_own_final_good:
  fixes rescueAim rejectsBeatitude allowableByCharity :: "'a \<Rightarrow> bool"
    and means :: "'a"
  assumes "rescueAim means"
    "rejectsBeatitude means"
    "\<forall> a. allowableByCharity a \<longrightarrow> \<not> rejectsBeatitude a"
  shows "rescueAim means \<and> \<not> allowableByCharity means"
  using assms by blast

lemma participation_in_person_has_priority_over_a_derived_bodily_good:
  fixes personal derivative :: "'g \<Rightarrow> bool"
    and greaterGround :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
    and spiritual bodily :: "'g"
  assumes "personal spiritual"
    "derivative bodily"
    "\<forall> x y. personal x \<longrightarrow> derivative y \<longrightarrow> greaterGround x y"
  shows "greaterGround spiritual bodily"
  using assms by blast

lemma equal_goodwill_in_one_respect_allows_unequal_nearness_in_another:
  fixes wishedBeatitude :: "'p \<Rightarrow> bool"
    and nearness :: "'p \<Rightarrow> 'r"
    and nearer farther :: "'p"
  assumes "wishedBeatitude nearer \<and> wishedBeatitude farther"
    "nearness nearer \<noteq> nearness farther"
  shows "\<not> (\<forall> x y. wishedBeatitude x \<longrightarrow> wishedBeatitude y \<longrightarrow> nearness x = nearness y)"
  using assms by blast

lemma the_good_wished_and_the_intensity_of_loving_are_different_comparisons:
  fixes greaterWished greaterIntensity :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and better closer :: "'p"
  assumes "greaterWished better closer"
    "greaterIntensity closer better"
    "\<forall> x y. greaterIntensity x y \<longrightarrow> \<not> greaterIntensity y x"
  shows "\<not> (\<forall> x y. greaterWished x y \<longrightarrow> greaterIntensity x y)"
  using assms by blast

lemma the_office_of_a_relationship_can_change_which_claim_is_prior:
  fixes priorIn :: "'o \<Rightarrow> 'p \<Rightarrow> 'p \<Rightarrow> bool"
    and kin citizen :: "'p"
    and family civic :: "'o"
  assumes "priorIn family kin citizen"
    "priorIn civic citizen kin"
    "\<forall> office x y. priorIn office x y \<longrightarrow> \<not> priorIn office y x"
  shows "family \<noteq> civic"
  using assms by metis

lemma a_parents_earlier_love_can_explain_a_difference_of_intensity:
  fixes beginsBefore lastsLonger stronger :: "'l \<Rightarrow> 'l \<Rightarrow> bool"
    and parental filial :: "'l"
  assumes "beginsBefore parental filial"
    "\<forall> x y. beginsBefore x y \<longrightarrow> lastsLonger x y"
    "\<forall> x y. lastsLonger x y \<longrightarrow> stronger x y"
  shows "stronger parental filial"
  using assms by blast

lemma the_historical_parental_comparison_is_qualified_by_the_ground_used:
  fixes higherGenerativeCause priorAsOrigin :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and father mother :: "'p"
  assumes "higherGenerativeCause father mother"
    "\<forall> x y. higherGenerativeCause x y \<longrightarrow> priorAsOrigin x y"
    "\<forall> x y. priorAsOrigin x y \<longrightarrow> \<not> priorAsOrigin y x"
  shows "priorAsOrigin father mother \<and> \<not> priorAsOrigin mother father"
  using assms by blast

lemma reverence_for_parents_and_intimate_union_with_a_spouse_can_coexist:
  fixes greaterReverence closerUnion :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and parent spouse :: "'p"
  assumes "greaterReverence parent spouse"
    "closerUnion spouse parent"
    "\<forall> x y. closerUnion x y \<longrightarrow> \<not> closerUnion y x"
  shows "greaterReverence parent spouse \<and> \<not> closerUnion parent spouse"
  using assms by blast

lemma the_effort_of_benefiting_another_explains_one_asymmetry_of_affection:
  fixes investsMoreEffort valuesFruitMore :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and giver receiver :: "'a"
  assumes "investsMoreEffort giver receiver"
    "\<forall> x y. investsMoreEffort x y \<longrightarrow> valuesFruitMore x y"
    "\<forall> x. \<not> valuesFruitMore x x"
  shows "giver \<noteq> receiver \<and> valuesFruitMore giver receiver"
  using assms by metis

lemma retaining_an_honest_reason_for_love_is_compatible_with_a_higher_priority:
  fixes retained :: "'r \<Rightarrow> bool"
    and overrides :: "'r \<Rightarrow> 'r \<Rightarrow> bool"
    and kinship nearnessToGod :: "'r"
  assumes "retained kinship"
    "overrides nearnessToGod kinship"
    "\<forall> r. \<not> overrides r r"
  shows "retained kinship \<and> nearnessToGod \<noteq> kinship"
  using assms by metis

end
