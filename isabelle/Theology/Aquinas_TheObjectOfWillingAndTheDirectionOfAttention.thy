theory Aquinas_TheObjectOfWillingAndTheDirectionOfAttention
  imports Aquinas_RankingTheIntellectAndWillInThemselvesAndInRelationToTheirObjects
begin

lemma a_ranking_by_the_universal_formal_object_of_a_power_does_not_prevent_another_power_from_directing_its_exercise:
  fixes intellect will :: "'kind"
    and rank :: "'kind \<Rightarrow> nat"
    and directs :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "rank will < rank intellect"
    "directs will intellect"
  shows "intellect \<noteq> will \<and> \<not> (\<forall> x y. directs x y \<longrightarrow> rank y < rank x)"
  proof -
  have d: "intellect \<noteq> will" using assms(1) by auto
  have n: "\<not> rank intellect < rank will" using assms(1) by auto
  show ?thesis using d n assms(2) by blast
qed

lemma a_thing_moved_as_to_its_end_can_still_move_the_exercise_of_the_power_which_presented_it:
  fixes intellect will :: "'kind"
    and specifies activates :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "specifies intellect will"
    "activates will intellect"
    "\<forall> x y. specifies x y \<longrightarrow> \<not> specifies y x"
  shows "(specifies intellect will \<and> activates will intellect \<and> \<not> specifies will intellect) \<and> \<not> (\<forall> x y. activates x y \<longrightarrow> specifies x y)"
  using assms by blast

lemma a_demand_for_an_earlier_volition_before_every_apprehension_would_exclude_a_first_apprehension_in_a_finite_explanation:
  fixes initial :: "'person"
    and stage :: "'person \<Rightarrow> nat"
    and understands wills :: "'person \<Rightarrow> bool"
  assumes "understands initial \<and> stage initial = 0"
    "\<forall> x. wills x \<longrightarrow> (\<exists> y. understands y \<and> stage y < stage x)"
  shows "\<not> (\<forall> x. understands x \<longrightarrow> (\<exists> y. wills y \<and> stage y < stage x)) \<and> \<not> wills initial"
  proof -
  have n: "\<not> stage y < stage initial" for y using assms(1) by simp
  show ?thesis using n assms by blast
qed

lemma learning_an_art_can_be_a_voluntarily_initiated_intellectual_undertaking:
  fixes engaged declined :: "'kind"
    and decides studies :: "'kind \<Rightarrow> bool"
  assumes "decides engaged \<and> \<not> decides declined"
    "\<forall> k. studies k \<longleftrightarrow> decides k"
  shows "(studies engaged \<and> \<not> studies declined) \<and> engaged \<noteq> declined"
  using assms by metis

lemma will_and_intellect_can_each_move_the_other_without_a_cycle_in_either_mode_of_causation:
  fixes intellect will :: "'kind"
    and presents directs final active :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "presents intellect will"
    "directs will intellect"
    "\<forall> x y. presents x y \<longrightarrow> final x y"
    "\<forall> x y. directs x y \<longrightarrow> active x y"
    "\<forall> x y. final x y \<longrightarrow> \<not> final y x"
    "\<forall> x y. active x y \<longrightarrow> \<not> active y x"
  shows "(final intellect will \<and> active will intellect) \<and> \<not> final will intellect \<and> \<not> active intellect will"
  proof -
  note h = intellect_and_will_move_each_other_under_different_causes[where intellect=intellect and will=will and presentsGood=presents and directsExercise=directs and finalCause=final and efficientCause=active, OF assms(1-4)]
  show ?thesis using h assms(5,6) by blast
qed

lemma one_common_end_can_explain_the_direction_of_multiple_offices_without_abolishing_their_own_ends:
  fixes king first second :: "'person"
    and cityOf :: "'person \<Rightarrow> 'kind"
    and realm :: "'kind"
    and serves :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and oversees :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "cityOf first \<noteq> cityOf second"
    "serves (cityOf first) realm \<and> serves (cityOf second) realm"
    "\<forall> g. serves (cityOf g) realm \<longrightarrow> oversees king g"
  shows "(oversees king first \<and> oversees king second \<and> first \<noteq> second) \<and> cityOf first \<noteq> cityOf second"
  using assms by metis

lemma the_power_of_a_resolve_to_direct_thought_and_outward_action_does_not_extend_to_every_vegetative_operation:
  fixes thinking eating digesting :: "'kind"
    and canDirect occurs :: "'kind \<Rightarrow> bool"
  assumes "canDirect thinking \<and> canDirect eating"
    "occurs digesting \<and> \<not> canDirect digesting"
  shows "(canDirect thinking \<and> canDirect eating \<and> \<not> canDirect digesting) \<and> \<not> (\<forall> a. occurs a \<longrightarrow> canDirect a)"
  using assms by blast

lemma being_known_and_being_sought_can_each_include_the_other_powers_activity_under_a_different_description:
  fixes agent :: "'person"
    and cognition volition :: "'kind"
    and understands wills :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and direction :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "understands agent volition \<and> wills agent cognition"
    "direction cognition volition"
    "\<forall> k. \<not> direction k k"
  shows "(understands agent volition \<and> wills agent cognition \<and> cognition \<noteq> volition) \<and> (\<exists> a. understands a volition \<and> wills a cognition)"
  using assms by metis

lemma reciprocal_precedence_under_two_descriptions_does_not_invert_the_direction_of_final_causation:
  fixes intellect will :: "'kind"
    and specifies activates :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "specifies intellect will"
    "activates will intellect"
    "\<forall> x y. specifies x y \<longrightarrow> \<not> specifies y x"
  shows "activates will intellect \<and> \<not> specifies will intellect"
  proof -
  note h = a_thing_moved_as_to_its_end_can_still_move_the_exercise_of_the_power_which_presented_it[where intellect=intellect and will=will and specifies=specifies and activates=activates, OF assms]
  show ?thesis using h by blast
qed

lemma a_first_apprehension_can_supply_a_will_to_investigate_followed_by_another_act_of_understanding:
  fixes initial resolve inquiry :: "'kind"
    and stage :: "'kind \<Rightarrow> nat"
    and understands wills :: "'kind \<Rightarrow> bool"
  assumes "understands initial \<and> wills resolve \<and> understands inquiry"
    "stage initial < stage resolve \<and> stage resolve < stage inquiry"
    "stage initial = 0"
  shows "(stage initial < stage inquiry \<and> initial \<noteq> inquiry) \<and> \<not> (\<exists> x. wills x \<and> stage x < stage initial)"
  using assms by auto

lemma denying_a_prior_deliberation_for_every_deliberation_leaves_a_further_question_about_its_first_cause:
  fixes firstInquiry :: "'person"
    and god :: "'kind"
    and firstApprehension earlierHumanCounsel :: "'person \<Rightarrow> bool"
    and higherIntellectual :: "'kind \<Rightarrow> bool"
    and firstCauseOf :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "firstApprehension firstInquiry"
    "\<forall> q. firstApprehension q \<longrightarrow> \<not> earlierHumanCounsel q"
    "\<forall> q. firstApprehension q \<longrightarrow> (\<exists> c. higherIntellectual c \<and> firstCauseOf c q)"
    "\<forall> c. higherIntellectual c \<longrightarrow> firstCauseOf c firstInquiry \<longrightarrow> c = god"
  shows "(higherIntellectual god \<and> firstCauseOf god firstInquiry) \<and> \<not> earlierHumanCounsel firstInquiry"
  using assms by metis

end
