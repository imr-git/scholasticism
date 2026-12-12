theory Aquinas_PrudentCommandAndTheOrderToAnEnd
  imports Aquinas_PriorGiftsAndTheRootOfADebt
begin

lemma ciceros_classification_of_foresight_excludes_divine_providence_only_if_prudence_requires_inquiry_from_doubt:
  fixes god :: "'kind"
    and provident prudent inquires doubts :: "'kind \<Rightarrow> bool"
  assumes "\<forall> a. provident a \<longrightarrow> prudent a"
    "\<forall> a. prudent a \<longrightarrow> inquires a"
    "\<forall> a. inquires a \<longrightarrow> doubts a"
    "\<not> doubts god"
  shows "\<not> provident god"
  using assms by auto

lemma an_eternal_plan_would_be_excluded_only_if_it_shared_the_duration_of_what_is_cared_for:
  fixes creature plan :: "'kind"
    and governs :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and eternal inGod :: "'kind \<Rightarrow> bool"
  assumes "governs plan creature"
    "\<not> eternal creature"
    "\<forall> p c. governs p c \<longrightarrow> eternal p \<longrightarrow> eternal c"
    "\<forall> p. inGod p \<longrightarrow> eternal p"
  shows "\<not> inGod plan"
  using assms by auto

lemma attributing_intention_and_understanding_to_one_plan_requires_composition_only_if_each_accounts_for_a_distinct_part:
  fixes plan :: "'kind"
    and requiresIntellect requiresWill composite divine :: "'kind \<Rightarrow> bool"
  assumes "requiresIntellect plan \<and> requiresWill plan"
    "\<forall> p. requiresIntellect p \<longrightarrow> requiresWill p \<longrightarrow> composite p"
    "\<forall> p. divine p \<longrightarrow> \<not> composite p"
  shows "\<not> divine plan"
  using assms by auto

lemma wisdoms_voyage_supplies_a_case_of_government_by_providence_with_no_claim_about_human_technical_mastery:
  fixes voyage :: "'kind"
    and hasSeaPath governedByProvidence :: "'kind \<Rightarrow> bool"
  assumes "hasSeaPath voyage"
    "\<forall> x. hasSeaPath x \<longrightarrow> governedByProvidence x"
  shows "\<exists> x. hasSeaPath x \<and> governedByProvidence x"
  using assms by auto

lemma in_an_intellectual_cause_the_good_order_of_effects_to_their_end_has_a_preexisting_account:
  fixes orderOfEnds :: "'person"
    and plan :: "'person \<Rightarrow> 'kind"
    and good created :: "'person \<Rightarrow> bool"
    and presentToMind providentialOrder :: "'kind \<Rightarrow> bool"
  assumes "good orderOfEnds"
    "\<forall> x. good x \<longrightarrow> created x"
    "\<forall> x. created x \<longrightarrow> presentToMind (plan x)"
    "\<forall> m. presentToMind m \<longrightarrow> m = plan orderOfEnds \<longrightarrow> providentialOrder m"
  shows "created orderOfEnds \<and> providentialOrder (plan orderOfEnds)"
  using order_to_an_end_preexists_in_the_divine_intellect[where order=orderOfEnds and plan=plan and good=good and created=created and presentToIntellect=presentToMind, OF assms(1-3)] assms(4)[rule_format,of "plan orderOfEnds"] by blast

lemma the_prudent_steward_orders_a_household_to_its_end_without_ordering_the_ultimate_end_to_any_higher_one:
  fixes household god :: "'kind"
    and directedTo :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and ultimate :: "'kind \<Rightarrow> bool"
  assumes "directedTo household god"
    "ultimate god"
    "\<forall> x y. ultimate x \<longrightarrow> \<not> directedTo x y"
  shows "directedTo household god \<and> \<not> (\<exists> y. directedTo god y)"
  using assms by auto

lemma issuing_a_correct_command_can_realize_prudence_without_the_prior_search_needed_by_an_uncertain_agent:
  fixes plan :: "'kind"
    and certain commands investigatesAbIgnorance prudent :: "'kind \<Rightarrow> bool"
  assumes "certain plan \<and> commands plan"
    "\<forall> a. certain a \<longrightarrow> commands a \<longrightarrow> prudent a"
    "\<forall> a. certain a \<longrightarrow> \<not> investigatesAbIgnorance a"
  shows "prudent plan \<and> \<not> investigatesAbIgnorance plan"
  using assms by auto

lemma a_single_unchanging_plan_can_be_executed_in_time_without_an_earlier_execution:
  fixes before after :: "'kind"
    and plan :: "'kind \<Rightarrow> 'kind"
    and executed :: "'kind \<Rightarrow> bool"
  assumes "plan before = plan after"
    "\<not> executed before"
    "executed after"
  shows "before \<noteq> after \<and> \<not> (\<forall> t u. plan t = plan u \<longrightarrow> (executed t \<longleftrightarrow> executed u))"
  proof (intro conjI notI)
  assume eq: "before = after"
  show False using assms(2,3) eq by simp
next
  assume h: "\<forall> t u. plan t = plan u \<longrightarrow> (executed t \<longleftrightarrow> executed u)"
  show False using h[THEN spec[where x=before], THEN spec[where x=after]] assms by blast
qed

lemma a_plan_can_presuppose_the_willing_of_its_end_without_adding_a_second_intrinsic_component:
  fixes intellect will goal :: "'kind"
    and ordersMeans willsEnd :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "intellect = will"
    "ordersMeans intellect goal"
    "\<forall> a e. ordersMeans a e \<longrightarrow> willsEnd will e"
  shows "ordersMeans intellect goal \<and> willsEnd intellect goal \<and> \<not> (intellect \<noteq> will)"
  using assms by auto

end
