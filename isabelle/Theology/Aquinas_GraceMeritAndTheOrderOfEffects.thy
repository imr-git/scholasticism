theory Aquinas_GraceMeritAndTheOrderOfEffects
  imports Aquinas_TheOrderOfLoveChoiceAndDirection
begin

lemma a_foreseen_return_supports_an_inference_to_merit_only_if_the_return_is_an_independent_ground_of_the_gift:
  fixes returning :: "'kind"
    and foreknown wholehearted mercy followsIndependently :: "'kind \<Rightarrow> bool"
  assumes "foreknown returning \<and> wholehearted returning"
    "\<forall> x. foreknown x \<longrightarrow> wholehearted x \<longrightarrow> mercy x"
    "\<forall> x. foreknown x \<longrightarrow> wholehearted x \<longrightarrow> mercy x \<longrightarrow> followsIndependently x"
  shows "mercy returning \<and> followsIndependently returning"
  using assms by auto

lemma the_presumption_that_only_foreseen_merit_can_explain_rational_choice_is_an_exhaustiveness_assumption:
  fixes reason foreseenMerit :: "'kind \<Rightarrow> bool"
  assumes "\<exists> r. reason r"
    "\<forall> r. reason r \<longrightarrow> foreseenMerit r"
  shows "\<exists> r. reason r \<and> foreseenMerit r"
  using assms by auto

lemma equal_nature_and_original_condition_explain_unequal_gifts_by_personal_merit_only_under_a_rule_for_equal_deserts:
  fixes first second :: "'kind"
    and nature originalCondition merit gift :: "'kind \<Rightarrow> nat"
  assumes "nature first = nature second"
    "originalCondition first = originalCondition second"
    "gift first \<noteq> gift second"
    "\<forall> x y. nature x = nature y \<longrightarrow> originalCondition x = originalCondition y \<longrightarrow> merit x = merit y \<longrightarrow> gift x = gift y"
  shows "merit first \<noteq> merit second"
  proof -
  have r: "nature first = nature second \<longrightarrow> originalCondition first = originalCondition second \<longrightarrow> merit first = merit second \<longrightarrow> gift first = gift second" using assms(4)[THEN spec[where x=first], THEN spec[where x=second]] .
  show ?thesis using r assms(1-3) by blast
qed

lemma tituss_exclusion_of_works_reaches_the_decree_if_an_external_meritorious_ground_would_also_ground_salvation:
  fixes priorWork groundsSalvation groundsPlan :: "'kind \<Rightarrow> bool"
  assumes "\<forall> w. priorWork w \<longrightarrow> \<not> groundsSalvation w"
    "\<forall> w. groundsPlan w \<longrightarrow> groundsSalvation w"
  shows "\<not> (\<exists> w. priorWork w \<and> groundsPlan w)"
  using assms by auto

lemma pauls_exclusion_of_all_prenatal_works_blocks_a_former_life_account_where_a_restriction_to_this_life_would_not:
  fixes jacob esau :: "'person"
    and didBefore meritsBy :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> e. \<not> didBefore jacob e"
    "\<forall> e. \<not> didBefore esau e"
    "\<forall> p e. meritsBy p e \<longrightarrow> didBefore p e"
  shows "\<not> (\<exists> e. meritsBy jacob e \<or> meritsBy esau e)"
  using absence_of_prior_deeds_excludes_a_prenatal_merit_of_choice[where jacob=jacob and esau=esau and didBefore=didBefore and meritsBy=meritsBy, OF assms] by blast

lemma the_earliest_saving_thought_cannot_be_an_unassisted_initiative_if_thought_itself_depends_on_grace:
  fixes firstStep savingThought aided unassisted :: "'kind \<Rightarrow> bool"
    and requires :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> s. firstStep s \<longrightarrow> (\<exists> t. savingThought t \<and> unassisted t \<and> requires s t)"
    "\<forall> t. savingThought t \<longrightarrow> aided t"
    "\<forall> t. aided t \<longrightarrow> \<not> unassisted t"
  shows "\<not> (\<exists> s. firstStep s)"
  using assms by blast

lemma the_free_use_of_a_gift_can_itself_be_inside_the_effect_of_grace:
  fixes faith work :: "'kind"
    and human voluntary aided independentMerit :: "'kind \<Rightarrow> bool"
  assumes "human faith"
    "human work"
    "\<forall> e. human e \<longrightarrow> voluntary e"
    "\<forall> e. human e \<longrightarrow> aided e"
    "\<forall> e. independentMerit e \<longrightarrow> \<not> aided e"
  shows "(voluntary faith \<and> \<not> independentMerit faith) \<and> (voluntary work \<and> \<not> independentMerit work) \<and> \<not> (\<forall> e. voluntary e \<longrightarrow> \<not> aided e)"
  proof -
  have h: "(voluntary faith \<and> aided faith) \<and> (voluntary work \<and> aided work) \<and> \<not> (\<forall> e. voluntary e \<longrightarrow> \<not> aided e)" by (rule faith_and_works_can_be_attributed_to_a_willing_recipient_and_to_the_giver_who_prepares_the_will[OF assms(1-4)])
  have f: "\<not> independentMerit faith" using gratuitous_justifying_grace_cannot_make_a_prior_claim_to_predestination_out_of_its_own_effect[where believes=faith and dependsOnGrace=aided and priorMerit=independentMerit] h assms(5) by blast
  show ?thesis using h f assms(5) by blast
qed

lemma two_particular_effects_can_have_distinct_causal_roles_without_assigning_the_whole_an_external_human_ground:
  fixes grace merit glory :: "'kind"
    and forEnd disposesTo :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and saving inside externalGround :: "'kind \<Rightarrow> bool"
  assumes "forEnd grace glory"
    "disposesTo merit glory"
    "\<forall> e. saving e \<longrightarrow> inside e"
    "\<forall> e. externalGround e \<longrightarrow> \<not> inside e"
  shows "(forEnd grace glory \<and> disposesTo merit glory) \<and> \<not> (\<exists> e. saving e \<and> externalGround e)"
  using merit_cannot_be_an_external_ground_of_the_whole_gift[where merit=saving and gift=inside and externalGround=externalGround, OF assms(3,4)] assms(1,2) by blast

lemma foreseen_good_use_can_explain_the_gift_as_its_end_without_being_an_earlier_merit:
  fixes grant use :: "'kind"
    and givenFor depends :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and priorMerit :: "'kind \<Rightarrow> bool"
  assumes "givenFor grant use"
    "depends use grant"
    "\<forall> x. priorMerit x \<longrightarrow> \<not> depends x grant"
  shows "givenFor grant use \<and> \<not> priorMerit use"
  using assms by auto

lemma a_first_source_of_the_order_and_a_local_reason_between_two_effects_answer_different_questions:
  fixes earlier later goodness :: "'kind"
    and included :: "'kind \<Rightarrow> bool"
    and fromSource explains :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "included earlier \<and> included later"
    "explains earlier later"
    "\<forall> x. included x \<longrightarrow> fromSource x goodness"
  shows "explains earlier later \<and> fromSource earlier goodness \<and> fromSource later goodness"
  using assms by auto

lemma the_order_of_a_wall_can_require_two_places_without_selecting_which_interchangeable_stone_fills_each:
  fixes left right :: "'kind"
    and stone other :: "'person"
    and fits :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "left \<noteq> right"
    "fits stone left \<and> fits stone right"
    "fits other left \<and> fits other right"
    "stone \<noteq> other"
  shows "((fits stone left \<and> fits other right) \<and> (fits other left \<and> fits stone right)) \<and> \<not> (\<forall> k. fits stone k \<longrightarrow> k = left) \<and> stone \<noteq> other"
  proof -
  have n: "\<not> (\<forall> k. fits stone k \<longrightarrow> k = left)" using assms(1,2) by blast
  show ?thesis using n assms by blast
qed

lemma granting_unequal_surpluses_can_leave_each_workers_agreed_due_intact:
  fixes early late :: "'kind"
    and paid baseline :: "'kind \<Rightarrow> nat"
  assumes "paid early = paid late"
    "baseline early \<le> paid early"
    "baseline late \<le> paid late"
    "baseline late < baseline early"
  shows "baseline early \<le> paid early \<and> baseline late \<le> paid late \<and> paid early - baseline early < paid late - baseline late"
  using assms by presburger

end
