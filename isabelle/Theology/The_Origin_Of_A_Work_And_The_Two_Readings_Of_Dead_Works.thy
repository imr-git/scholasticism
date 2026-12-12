theory The_Origin_Of_A_Work_And_The_Two_Readings_Of_Dead_Works
  imports Lombard_Repentance_And_Undivided_Conversion_Arguments The_Past_Act_Its_Acceptance_And_The_Interruption_Of_Its_Fruit
begin

lemma the_argument_from_natural_generation_needs_a_common_scale_of_difficulty_for_revivifying_both_kinds_of_work:
  fixes interrupted barren :: "'w"
    and easier :: "'w \<Rightarrow> 'w \<Rightarrow> bool"
    and canLive :: "'w \<Rightarrow> bool"
  assumes "canLive interrupted"
    "easier barren interrupted"
    "\<forall> a c. easier a c \<longrightarrow> canLive c \<longrightarrow> canLive a"
  shows "canLive barren"
  using assms by blast

lemma one_and_the_same_restorative_act_can_revive_a_previously_charitable_work_without_reviving_an_act_originally_devoid_of_charity:
  fixes earlier barren :: "'w"
    and fromCharity wasAlive interrupted revived :: "'w \<Rightarrow> bool"
  assumes "fromCharity earlier"
    "\<not> fromCharity barren"
    "\<forall> w. wasAlive w \<longleftrightarrow> fromCharity w"
    "interrupted earlier"
    "\<forall> w. wasAlive w \<longrightarrow> interrupted w \<longrightarrow> revived w"
    "\<forall> w. revived w \<longrightarrow> wasAlive w"
  shows "revived earlier \<and> \<not> revived barren \<and> earlier \<noteq> barren"
  by (rule good_works_once_alive_by_charity_can_revive_after_penance_while_works_born_dead_cannot[where earlier=earlier and barren=barren and fromCharity=fromCharity and wasAlive=wasAlive and interrupted=interrupted and revived=revived, OF assms(1-6)])

lemma removing_a_present_defect_would_suffice_if_current_charity_were_the_only_condition_for_the_past_works_life:
  fixes pastWorkLives presentCharity presentDefect :: "bool"
  assumes "presentCharity"
    "presentCharity \<longrightarrow> \<not> presentDefect"
    "\<not> presentDefect \<longrightarrow> pastWorkLives"
  shows "pastWorkLives"
  using assms by blast

lemma the_removal_of_a_present_defect_does_not_alter_the_origin_of_a_work_formed_without_charity:
  fixes work :: "'w"
    and origin currentObstacle :: "'w \<Rightarrow> bool"
    and converted :: "bool"
  assumes "\<not> origin work"
    "converted"
    "converted \<longrightarrow> \<not> currentObstacle work"
  shows "\<not> currentObstacle work \<and> \<not> meritCanBearFruit origin currentObstacle work"
  by (rule a_work_lacking_charity_at_its_origin_does_not_acquire_that_origin_from_a_later_conversion[where work=work and formerlyInCharity=origin and presentObstacle=currentObstacle, OF assms(1)], rule mp[OF assms(3,2)])

lemma the_argument_from_jeromes_promise_requires_that_gods_remembering_a_good_deed_always_mean_an_eternal_reward:
  fixes deed :: "'w"
    and good remembered meritsLife :: "'w \<Rightarrow> bool"
  assumes "good deed"
    "\<forall> w. good w \<longrightarrow> remembered w"
    "\<forall> w. remembered w \<longrightarrow> meritsLife w"
  shows "meritsLife deed"
  using assms by blast

lemma the_schismatics_confession_can_have_a_lesser_consequence_at_judgment_without_entitling_him_to_the_kingdom:
  fixes confession :: "'a"
    and praiseworthy mayMitigate charity meritsLife :: "'a \<Rightarrow> bool"
  assumes "praiseworthy confession"
    "mayMitigate confession"
    "\<not> charity confession"
    "\<forall> a. meritsLife a \<longrightarrow> charity a"
  shows "(praiseworthy confession \<and> mayMitigate confession \<and> \<not> meritsLife confession) \<and> \<not> (\<forall> a. praiseworthy a \<longrightarrow> meritsLife a)"
  by (rule praiseworthy_confession_under_suffering_and_its_possible_lesser_penalty_are_distinct_from_merit_for_eternal_life[where confession=confession and praiseworthy=praiseworthy and mayMitigate=mayMitigate and charity=charity and meritsLife=meritsLife, OF assms(1-4)])

lemma pauls_case_of_almsgiving_without_charity_excludes_its_meritorious_profit_even_where_its_outward_object_is_good:
  fixes alms :: "'w"
    and goodInKind fromCharity profitsForLife :: "'w \<Rightarrow> bool"
  assumes "goodInKind alms"
    "\<not> fromCharity alms"
    "\<forall> w. profitsForLife w \<longrightarrow> fromCharity w"
  shows "goodInKind alms \<and> \<not> profitsForLife alms \<and> \<not> (\<forall> w. goodInKind w \<longrightarrow> profitsForLife w)"
  using assms by blast

lemma a_death_dealing_sin_and_an_outward_good_lacking_a_living_principle_require_different_explanations_of_deadness:
  fixes wrong alms :: "'w"
    and kills goodInKind fromCharity abolished meritsLife :: "'w \<Rightarrow> bool"
  assumes "kills wrong"
    "\<forall> w. kills w \<longrightarrow> abolished w"
    "goodInKind alms \<and> \<not> fromCharity alms"
    "\<forall> w. meritsLife w \<longrightarrow> fromCharity w"
    "\<forall> w. kills w \<longrightarrow> \<not> goodInKind w"
  shows "abolished wrong \<and> (goodInKind alms \<and> \<not> meritsLife alms) \<and> wrong \<noteq> alms"
  using assms by blast

end
