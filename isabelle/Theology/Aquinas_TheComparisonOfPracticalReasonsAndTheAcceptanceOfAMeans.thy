theory Aquinas_TheComparisonOfPracticalReasonsAndTheAcceptanceOfAMeans
  imports Aquinas_TheFacultyOfChoosingItsActsAndItsAcquiredDispositions Judgment_Preference_And_Practical_Ends
begin

lemma the_presence_of_reason_wherever_free_choice_is_found_does_not_classify_the_two_under_one_power:
  fixes human :: "'subject"
    and reason appetite :: "'power"
    and has :: "'subject \<Rightarrow> 'power \<Rightarrow> bool"
    and canDiscern :: "'power \<Rightarrow> bool"
  assumes "has human reason"
    "\<forall> s. has s reason \<longrightarrow> has s appetite"
    "canDiscern reason \<and> \<not> canDiscern appetite"
  shows "(has human reason \<and> has human appetite) \<and> reason \<noteq> appetite \<and> \<not> (\<forall> p q. has human p \<longrightarrow> has human q \<longrightarrow> p = q)"
  using assms by blast

lemma a_verdict_and_its_acceptance_can_perfect_one_deliberation_in_distinct_acts:
  fixes comparison verdict decision :: "'act"
    and before :: "'act \<Rightarrow> 'act \<Rightarrow> bool"
    and objectOf :: "'act \<Rightarrow> 'good"
  assumes "before comparison verdict"
    "before verdict decision"
    "\<forall> x y z. before x y \<longrightarrow> before y z \<longrightarrow> before x z"
    "\<forall> x. \<not> before x x"
    "objectOf verdict = objectOf decision"
  shows "(before comparison decision \<and> verdict \<noteq> decision) \<and> \<not> (\<forall> a b. objectOf a = objectOf b \<longrightarrow> a = b)"
  proof -
  note h = a_judgment_can_conclude_comparison_and_precede_the_choice_it_explains[where comparison=comparison and verdict=verdict and decision=decision and precedesAct=before and objectOf=objectOf, OF assms]
  show ?thesis using h assms by blast
qed

lemma choosing_the_option_one_has_compared_does_not_assign_the_prior_comparison_to_the_appetitive_power:
  fixes reason appetite :: "'power"
    and first second :: "'object"
    and evaluates prefers :: "'power \<Rightarrow> 'object \<Rightarrow> 'object \<Rightarrow> bool"
  assumes "evaluates reason first second"
    "prefers appetite first second"
    "\<forall> p x y. evaluates p x y \<longrightarrow> p = reason"
    "appetite \<noteq> reason"
  shows "(evaluates reason first second \<and> prefers appetite first second \<and> \<not> evaluates appetite first second) \<and> \<not> (\<forall> p x y. prefers p x y \<longrightarrow> evaluates p x y)"
  using assms by blast

lemma aristotles_deliberate_desire_excludes_an_unattainable_wish_from_choice_while_placing_choice_among_appetitive_acts:
  fixes attainable impossible :: "'object"
    and chosen inPower desired :: "'object \<Rightarrow> bool"
  assumes "chosen attainable"
    "desired impossible \<and> \<not> inPower impossible"
    "\<forall> x. chosen x \<longrightarrow> desired x \<and> inPower x"
  shows "(desired attainable \<and> inPower attainable) \<and> (desired impossible \<and> \<not> chosen impossible) \<and> \<not> (\<forall> x. desired x \<longrightarrow> chosen x)"
  using assms by blast

lemma a_deliberated_choice_can_be_rational_in_its_order_and_appetitive_in_its_motion:
  fixes selection :: "'act"
    and chosen movesToGood ordered appetitive rationalForm :: "'act \<Rightarrow> bool"
  assumes "\<forall> a. chosen a \<longrightarrow> movesToGood a \<and> ordered a"
    "\<forall> a. movesToGood a \<longrightarrow> appetitive a"
    "\<forall> a. ordered a \<longrightarrow> rationalForm a"
    "chosen selection"
  shows "(appetitive selection \<and> rationalForm selection) \<and> \<not> (\<forall> a. rationalForm a \<longrightarrow> \<not> appetitive a)"
  proof -
  note h = choice_is_appetite_informed_by_reason[where chosen=chosen and movesToGood=movesToGood and orderedByJudgment=ordered and appetitive=appetitive and rationalForm=rationalForm and a=selection, OF assms]
  show ?thesis using h by blast
qed

lemma the_utility_of_the_selected_means_classifies_its_acceptance_as_appetitive_in_respect_of_its_object:
  fixes route :: "'object"
    and means useful soughtAsGood appetitive compared :: "'object \<Rightarrow> bool"
  assumes "means route"
    "\<forall> x. means x \<longrightarrow> useful x"
    "\<forall> x. useful x \<longrightarrow> soughtAsGood x"
    "\<forall> x. soughtAsGood x \<longrightarrow> appetitive x"
    "compared route"
  shows "(compared route \<and> appetitive route) \<and> (useful route \<and> soughtAsGood route)"
  proof -
  note h = choice_of_a_means_has_an_appetitive_formal_object[where step=route and means=means and useful=useful and soughtAsGood=soughtAsGood and appetitiveAct=appetitive, OF assms(1-4)]
  show ?thesis using h assms by blast
qed

lemma appetite_can_follow_a_rational_presentation_while_its_determining_act_remains_acceptance:
  fixes chosen rejected :: "'object"
    and presented accepts :: "'object \<Rightarrow> bool"
  assumes "\<forall> x. accepts x \<longrightarrow> presented x"
    "accepts chosen"
    "presented rejected \<and> \<not> accepts rejected"
  shows "(presented chosen \<and> accepts chosen) \<and> (presented rejected \<and> \<not> accepts rejected) \<and> \<not> (\<forall> x. presented x \<longrightarrow> accepts x)"
  using assms by blast

lemma the_two_termini_of_counsel_distinguish_the_sentence_of_reason_from_the_acceptance_of_the_good_it_points_out:
  fixes before after :: "'moment"
    and route :: "'good"
    and judged accepted :: "'moment \<Rightarrow> 'good \<Rightarrow> bool"
  assumes "judged before route \<and> \<not> accepted before route"
    "judged after route \<and> accepted after route"
  shows "before \<noteq> after \<and> (\<exists> t. judged t route \<and> accepted t route) \<and> \<not> (\<forall> t. judged t route \<longrightarrow> accepted t route)"
  using assms by blast

lemma a_preference_can_retain_the_order_of_a_comparison_without_performing_the_comparison:
  fixes chosen rejected :: "'object"
    and reason appetite :: "'power"
    and ranks prefers :: "'power \<Rightarrow> 'object \<Rightarrow> 'object \<Rightarrow> bool"
  assumes "ranks reason chosen rejected"
    "\<forall> x y. ranks reason x y \<longrightarrow> \<not> ranks reason y x"
    "\<forall> x y. prefers appetite x y \<longleftrightarrow> ranks reason x y"
    "\<forall> x y. \<not> ranks appetite x y"
  shows "(prefers appetite chosen rejected \<and> \<not> prefers appetite rejected chosen) \<and> \<not> ranks appetite chosen rejected \<and> chosen \<noteq> rejected"
  using assms by metis

end
