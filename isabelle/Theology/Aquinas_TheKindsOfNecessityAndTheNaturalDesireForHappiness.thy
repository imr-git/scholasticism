theory Aquinas_TheKindsOfNecessityAndTheNaturalDesireForHappiness
  imports Aquinas_ReasonablePersuasionAndTheExecutionOfSensitiveDesire Moral_Voluntary Merit_And_The_Desire_For_Happiness
begin

lemma necessity_under_which_an_agent_suffers_against_its_will_cannot_be_extended_to_every_necessary_truth_about_willing:
  fixes mortality freeAct :: "'kind"
    and necessary coercive voluntary :: "'kind \<Rightarrow> bool"
  assumes "necessary mortality \<and> coercive mortality"
    "necessary freeAct \<and> voluntary freeAct"
    "\<forall> a. voluntary a \<longrightarrow> \<not> coercive a"
  shows "(necessary freeAct \<and> \<not> coercive freeAct) \<and> mortality \<noteq> freeAct \<and> \<not> (\<forall> a. necessary a \<longrightarrow> coercive a)"
  using assms by metis

lemma the_capacity_to_choose_alternatives_in_one_matter_does_not_make_every_object_of_will_reversible:
  fixes happiness road :: "'kind"
    and canChoose canDecline :: "'kind \<Rightarrow> bool"
  assumes "canChoose road \<and> canDecline road"
    "canChoose happiness \<and> \<not> canDecline happiness"
  shows "(\<exists> x. canChoose x \<and> canDecline x) \<and> \<not> (\<forall> x. canChoose x \<longrightarrow> canDecline x) \<and> road \<noteq> happiness"
  using assms by metis

lemma control_over_deliberate_choices_does_not_make_every_desire_an_object_of_choice:
  fixes journey happiness :: "'kind"
    and willing elected masterOf :: "'kind \<Rightarrow> bool"
  assumes "elected journey \<and> willing journey"
    "\<forall> x. elected x \<longrightarrow> masterOf x"
    "willing happiness \<and> \<not> elected happiness"
  shows "(masterOf journey \<and> willing happiness) \<and> \<not> (\<forall> x. willing x \<longrightarrow> elected x)"
  using assms by blast

lemma the_common_desire_for_happiness_implies_necessity_only_with_a_bridge_from_contingency_to_an_exception:
  fixes seeksHappy rejectsMisery seeksBargain :: "'person \<Rightarrow> bool"
    and contingently :: "bool"
  assumes "\<forall> p. seeksHappy p \<and> rejectsMisery p"
    "\<exists> p. \<not> seeksBargain p"
    "contingently \<longrightarrow> (\<exists> p. \<not> seeksHappy p)"
  shows "(\<forall> p. seeksHappy p) \<and> \<not> contingently \<and> \<not> (\<forall> p. seeksBargain p)"
  proof -
  note h = a_common_desire_for_happiness_can_survive_a_counterexample_to_the_mimes_market_claim[where seeksHappy=seeksHappy and rejectsMisery=rejectsMisery and seeksBargain=seeksBargain, OF assms(1-2)]
  show ?thesis using h assms(3) by blast
qed

lemma the_sum_of_a_triangles_angles_follows_from_the_parallel_angle_equalities_and_the_straight_angle:
  fixes alpha beta gamma firstPart secondPart exterior right :: "'kind"
    and add :: "'kind \<Rightarrow> 'kind \<Rightarrow> 'kind"
  assumes "alpha = firstPart \<and> beta = secondPart"
    "exterior = add firstPart secondPart"
    "add exterior gamma = add right right"
  shows "(exterior = add alpha beta) \<and> add (add alpha beta) gamma = add right right"
  using assms by metis

lemma what_is_needed_to_make_a_journey_convenient_can_be_absent_from_a_successful_journey:
  fixes onFoot :: "'kind"
    and reaches rides travelsWell :: "'kind \<Rightarrow> bool"
  assumes "reaches onFoot \<and> \<not> rides onFoot"
    "\<forall> j. travelsWell j \<longrightarrow> rides j"
  shows "(reaches onFoot \<and> \<not> travelsWell onFoot) \<and> \<not> (\<forall> j. reaches j \<longrightarrow> rides j)"
  using assms by blast

lemma the_very_act_of_elicited_willing_excludes_coercion_in_that_same_respect:
  fixes act :: "'kind"
    and elicited inclined coercive imposedCircumstances :: "'kind \<Rightarrow> bool"
  assumes "elicited act"
    "\<forall> x. elicited x \<longrightarrow> inclined x"
    "\<forall> x. coercive x \<longrightarrow> \<not> inclined x"
    "imposedCircumstances act"
  shows "(inclined act \<and> \<not> coercive act) \<and> imposedCircumstances act"
  proof -
  note h = elicited_willing_excludes_coercion[where elicited=elicited and fromInclination=inclined and violent=coercive and a=act, OF assms(2,3,1)]
  show ?thesis using h assms by blast
qed

lemma willing_a_sea_crossing_with_one_available_means_can_require_the_ship_without_any_external_constraint:
  fixes crossing ship :: "'kind"
    and wills forced :: "'kind \<Rightarrow> bool"
    and available :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "wills crossing"
    "\<forall> m. available crossing m \<longrightarrow> m = ship"
    "\<forall> e. wills e \<longrightarrow> (\<exists> m. available e m \<and> wills m)"
    "\<not> forced ship"
  shows "(wills crossing \<and> wills ship \<and> \<not> forced ship) \<and> \<not> (\<forall> m. wills m \<longrightarrow> forced m)"
  proof -
  note h = a_sole_necessary_means_inherits_a_willed_end[where crossing=crossing and vessel=ship and wills=wills and availableThrough=available, OF assms(1-3)]
  show ?thesis using h assms by blast
qed

lemma a_common_final_orientation_can_persist_across_distinct_realizations_of_practical_choice:
  fixes first second :: "'person"
    and happiness :: "'kind"
    and finalAim selection :: "'person \<Rightarrow> 'kind"
  assumes "\<forall> p. finalAim p = happiness"
    "selection first \<noteq> selection second"
  shows "(finalAim first = finalAim second \<and> selection first \<noteq> selection second) \<and> \<not> (\<forall> p q. finalAim p = finalAim q \<longrightarrow> selection p = selection q)"
  using assms by metis

lemma a_uniform_willing_in_accordance_with_nature_is_compatible_with_the_absence_of_external_coercion:
  fixes actual :: "'kind"
    and inclines forced :: "'kind \<Rightarrow> bool"
  assumes "\<forall> k. inclines k"
    "\<forall> k. inclines k \<longrightarrow> \<not> forced k"
  shows "(\<forall> k. \<not> forced k) \<and> inclines actual"
  using assms by blast

lemma the_certainty_of_a_first_principle_and_a_choice_between_means_belong_to_different_offices:
  fixes left right :: "'kind"
    and eligible :: "'kind \<Rightarrow> bool"
    and respectsPrinciple :: "'kind \<Rightarrow> bool"
  assumes "eligible left \<and> eligible right"
    "\<forall> x. eligible x \<longrightarrow> respectsPrinciple x"
    "left \<noteq> right"
  shows "(respectsPrinciple left \<and> respectsPrinciple right) \<and> \<not> (\<forall> x y. respectsPrinciple x \<longrightarrow> respectsPrinciple y \<longrightarrow> x = y)"
  using assms by blast

lemma choosing_the_route_to_an_end_does_not_make_that_end_one_of_the_routes_under_deliberation:
  fixes happiness path :: "'kind"
    and willing elected meansToEnd :: "'kind \<Rightarrow> bool"
  assumes "willing happiness"
    "\<not> meansToEnd happiness"
    "elected path"
    "\<forall> x. elected x \<longrightarrow> meansToEnd x"
  shows "(willing happiness \<and> \<not> elected happiness) \<and> meansToEnd path \<and> path \<noteq> happiness"
  using assms by metis

end
