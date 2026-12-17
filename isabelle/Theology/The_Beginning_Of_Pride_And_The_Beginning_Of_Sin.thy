theory The_Beginning_Of_Pride_And_The_Beginning_Of_Sin
  imports Wealth_As_Instrument_And_The_Range_Of_Pauls_Warning
begin

lemma identifying_every_root_with_one_unique_beginning_excludes_pride_only_if_root_and_beginning_have_the_same_explanatory_order:
  fixes greed pride :: "'v"
    and root beginning :: "'v \<Rightarrow> bool"
  assumes "root greed"
    "\<forall> v. root v \<longrightarrow> beginning v"
    "\<forall> x y. beginning x \<longrightarrow> beginning y \<longrightarrow> x = y"
    "greed \<noteq> pride"
  shows "beginning greed \<and> \<not> beginning pride"
  using assms by blast

lemma if_departure_is_a_particular_prior_fault_the_objection_blocks_an_exceptionless_strict_priority_of_pride:
  fixes pride departure :: "'v"
    and fault :: "'v \<Rightarrow> bool"
    and before :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
  assumes "fault departure"
    "before departure pride"
    "\<forall> x y. before x y \<longrightarrow> \<not> before y x"
  shows "\<not> (\<forall> v. fault v \<longrightarrow> before pride v)"
  using assms by blast

lemma departure_can_enter_the_account_as_an_aspect_common_to_faults_or_as_the_first_specific_refusal_of_submission:
  fixes deviation rebellion :: "'f"
    and fault markedByAversion refusalOfHighest speciesOfPride :: "'f \<Rightarrow> bool"
  assumes "fault deviation"
    "\<forall> f. fault f \<longrightarrow> markedByAversion f"
    "refusalOfHighest rebellion"
    "\<forall> f. refusalOfHighest f \<longrightarrow> speciesOfPride f"
  shows "markedByAversion deviation \<and> speciesOfPride rebellion"
  using assms by blast

lemma the_two_loves_in_augustine_distinguish_the_cities_before_the_objector_draws_a_conclusion_about_the_beginning_of_each_fault:
  fixes earthly heavenly :: "'c"
    and selfLove divineLove :: "'l"
    and forms :: "'l \<Rightarrow> 'c \<Rightarrow> bool"
    and beginsEarthly :: "'l \<Rightarrow> bool"
  assumes "forms selfLove earthly \<and> forms divineLove heavenly"
    "\<not> forms divineLove earthly"
    "\<forall> l. forms l earthly \<longrightarrow> beginsEarthly l"
  shows "(beginsEarthly selfLove \<and> selfLove \<noteq> divineLove) \<and> earthly \<noteq> heavenly"
  using assms by blast

lemma disordered_love_of_self_and_desire_for_excellence_can_describe_one_intention_when_the_agent_wants_that_excellence_as_a_good_for_himself:
  fixes seeker :: "'p"
    and excessiveExcellence wantsOwnGood selfLove disordered :: "'p \<Rightarrow> bool"
  assumes "excessiveExcellence seeker"
    "\<forall> p. excessiveExcellence p \<longrightarrow> wantsOwnGood p"
    "\<forall> p. wantsOwnGood p \<longrightarrow> selfLove p"
    "\<forall> p. excessiveExcellence p \<longrightarrow> disordered p"
  shows "excessiveExcellence seeker \<and> selfLove seeker \<and> disordered seeker"
  using assms by blast

lemma the_direction_from_pride_to_fault_in_aquinass_latin_does_not_follow_from_naming_sin_as_prides_beginning_in_the_greek_clause:
  fixes pride sin :: "'d"
  assumes "pride \<noteq> sin"
  shows "\<exists>first. first sin pride \<and> \<not> first pride sin"
proof -
 show ?thesis
   by (rule exI[of _ "\<lambda>x y. x = sin \<and> y = pride"]) (use assms in simp)
qed

lemma the_promised_excellence_can_be_first_in_intention_while_the_resources_that_make_pursuit_possible_are_first_in_execution:
  fixes pride greed :: "'v"
    and desiredEnd suppliesMeans firstIntended executionRoot :: "'v \<Rightarrow> bool"
  assumes "desiredEnd pride"
    "suppliesMeans greed"
    "\<forall> v. desiredEnd v \<longrightarrow> firstIntended v"
    "\<forall> v. suppliesMeans v \<longrightarrow> executionRoot v"
    "\<not> desiredEnd greed"
  shows "(firstIntended pride \<and> executionRoot greed) \<and> pride \<noteq> greed"
proof -
 note r = the_root_in_execution_differs_from_the_beginning_in_intention[where endSought=desiredEnd and suppliesMeans=suppliesMeans and firstInIntention=firstIntended and rootInExecution=executionRoot and pride=pride and avarice=greed, OF assms(1-4)]
 from r assms(1,5) show ?thesis by blast
qed

end
