theory Aquinas_TheSheepsEstimateTheOrderOfCounselAndFreeJudgment
  imports Aquinas_TheExternalGoodAndTheTwoDirectionsOfAnIntellectualAct Moral_Hatred Moral_Counsel
begin

lemma a_universal_requirement_of_prior_inquiry_for_choice_would_block_choice_for_a_knower_with_immediate_practical_judgment:
  fixes chooses inquired available :: "'kind \<Rightarrow> bool"
    and freePower :: "bool"
  assumes "\<forall> x. chooses x \<longrightarrow> inquired x"
    "\<forall> x. \<not> inquired x"
    "freePower \<longrightarrow> (\<exists> x. available x \<and> chooses x)"
  shows "\<not> freePower \<and> \<not> (\<exists> x. chooses x)"
  using assms by blast

lemma certainty_about_two_natural_goods_does_not_determine_which_one_is_chosen_without_a_rule_selecting_between_them:
  fixes one other :: "'kind"
    and goodKnown selected :: "'kind \<Rightarrow> bool"
  assumes "goodKnown one \<and> goodKnown other"
    "selected one \<and> \<not> selected other"
  shows "\<not> (\<forall> x y. (goodKnown x \<longleftrightarrow> goodKnown y) \<longrightarrow> (selected x \<longleftrightarrow> selected y))"
  using assms by blast

lemma unequal_grades_of_intellectual_perfection_exclude_a_common_degree_of_free_choice_only_under_a_strict_grade_transfer:
  fixes lower higher :: "'kind"
    and understanding freedom :: "'kind \<Rightarrow> nat"
  assumes "understanding lower < understanding higher"
    "freedom lower = freedom higher"
  shows "\<not> (\<forall> x y. understanding x < understanding y \<longrightarrow> freedom x < freedom y)"
  using assms by (metis less_irrefl)

lemma the_comparison_of_dignities_transfers_free_judgment_if_that_perfection_is_available_in_the_higher_intellectual_mode:
  fixes human angel :: "'person"
    and dignity :: "'person \<Rightarrow> nat"
    and freeJudgment discursive :: "'person \<Rightarrow> bool"
  assumes "freeJudgment human \<and> discursive human"
    "dignity human < dignity angel"
    "\<forall> x y. freeJudgment x \<longrightarrow> dignity x < dignity y \<longrightarrow> freeJudgment y"
    "\<not> discursive angel"
  shows "freeJudgment angel \<and> \<not> (\<forall> x. freeJudgment x \<longrightarrow> discursive x)"
  using assms by blast

lemma the_arrows_direction_and_the_sheeps_flight_distinguish_external_direction_from_an_animals_own_fixed_estimation:
  fixes arrow sheep wolf :: "'person"
    and isWolf judges freeInThisAction :: "'person \<Rightarrow> bool"
    and threat avoids :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "\<not> judges arrow"
    "judges sheep \<and> \<not> freeInThisAction sheep"
    "isWolf wolf"
    "\<forall> x. isWolf x \<longrightarrow> threat sheep x"
    "\<forall> x y. threat x y \<longrightarrow> avoids x y"
  shows "(avoids sheep wolf \<and> arrow \<noteq> sheep) \<and> \<not> (\<forall> x. judges x \<longrightarrow> freeInThisAction x)"
  using aversion_to_a_kind_without_concept_of_universality[where wolf=isWolf and perceivesThreat=threat and avoids=avoids and sheep=sheep] assms by metis

lemma two_distinct_options_under_the_universal_account_of_good_allow_free_practical_judgment_without_making_every_option_good:
  fixes angel :: "'person"
    and forbidden :: "'kind"
    and intellectual freelyJudges :: "'person \<Rightarrow> bool"
    and openTo :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "intellectual angel"
    "\<forall> x. intellectual x \<longrightarrow> (\<exists> a b. a \<noteq> b \<and> openTo x a \<and> openTo x b)"
    "\<forall> x a b. a \<noteq> b \<longrightarrow> openTo x a \<longrightarrow> openTo x b \<longrightarrow> freelyJudges x"
    "\<not> openTo angel forbidden"
  shows "freelyJudges angel \<and> \<not> (\<forall> x. openTo angel x)"
  using universal_judgment_allows_choice_of_particular_goods[where angel=angel and intellectual=intellectual and deliberatesFreely=freelyJudges and openTo=openTo] assms by blast

lemma the_need_for_inquiry_in_an_uncertain_human_choice_leaves_open_choice_on_an_immediate_practical_judgment:
  fixes humanCase angelCase :: "'kind"
    and chosen judged uncertain investigated :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. chosen x \<longrightarrow> judged x"
    "\<forall> x. judged x \<longrightarrow> uncertain x \<longrightarrow> investigated x"
    "chosen humanCase \<and> uncertain humanCase"
    "chosen angelCase \<and> \<not> investigated angelCase"
  shows "investigated humanCase \<and> (judged angelCase \<and> \<not> (\<forall> x. chosen x \<longrightarrow> investigated x))"
  using uncertainty_calls_for_inquiry[where chosen=chosen and judged=judged and uncertain=uncertain and investigated=investigated and g=humanCase] assms by blast

lemma perfection_can_require_determination_to_the_higher_good_without_requiring_a_determinate_choice_of_every_subordinate_good:
  fixes higher subordinate :: "'kind"
    and required determined :: "'kind \<Rightarrow> bool"
  assumes "required higher"
    "\<forall> g. required g \<longrightarrow> determined g"
    "\<not> determined subordinate"
  shows "(determined higher \<and> \<not> required subordinate) \<and> higher \<noteq> subordinate"
  using assms by metis

lemma the_same_absence_of_coercion_can_accompany_unequal_excellence_in_judgment:
  fixes lower higher :: "'person"
    and coerced :: "'person \<Rightarrow> bool"
    and excellence :: "'person \<Rightarrow> nat"
  assumes "\<not> coerced lower \<and> \<not> coerced higher"
    "excellence lower < excellence higher"
  shows "(\<not> coerced lower \<longleftrightarrow> \<not> coerced higher) \<and> \<not> (\<forall> x y. (\<not> coerced x \<longleftrightarrow> \<not> coerced y) \<longrightarrow> excellence x = excellence y)"
  using assms by (metis less_irrefl)

end
