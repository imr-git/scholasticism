theory Aquinas_TheCrownAndTheCertaintyOfTheEnd
  imports Aquinas_GraceMeritAndTheOrderOfEffects
begin

lemma a_change_of_holder_refutes_infallible_assignment_only_if_the_formers_present_title_was_an_infallible_assignment:
  fixes former later :: "'person"
    and crown :: "'kind"
    and title allotted keeps :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "title former crown"
    "\<not> keeps former crown \<and> keeps later crown"
    "\<forall> x c. title x c \<longrightarrow> allotted x c"
  shows "\<not> (\<forall> x c. allotted x c \<longrightarrow> keeps x c) \<and> former \<noteq> later"
  proof -
  have d: "former \<noteq> later" using assms(2) by auto
  have n: "\<not> (\<forall> x c. allotted x c \<longrightarrow> keeps x c)" using assms by blast
  show ?thesis using d n by blast
qed

lemma the_objection_about_peter_requires_one_possible_history_containing_both_election_and_final_loss:
  fixes elected finalFault saved :: "'kind \<Rightarrow> bool"
  assumes "\<exists> w. elected w \<and> finalFault w"
    "\<forall> w. finalFault w \<longrightarrow> \<not> saved w"
  shows "\<not> (\<forall> w. elected w \<longrightarrow> saved w)"
  using assms by auto

lemma retaining_a_power_of_alternative_choice_excludes_certainty_only_if_it_licenses_reversal_within_the_actual_decree:
  fixes actual other :: "'person"
    and now :: "'kind"
    and chosen :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<not> chosen other now"
    "\<forall> w. \<not> chosen w now \<longrightarrow> (\<exists> t. \<not> chosen actual t)"
  shows "\<not> (\<forall> t. chosen actual t)"
  using assms by auto

lemma certainty_of_prepared_liberation_excludes_an_ineffective_preparation_for_the_person_it_pertains_to:
  fixes prepared effective :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and liberated :: "'person \<Rightarrow> bool"
  assumes "\<forall> b p. prepared b p \<longrightarrow> effective b p"
    "\<forall> b p. effective b p \<longrightarrow> liberated p"
  shows "\<not> (\<exists> p b. prepared b p \<and> \<not> liberated p)"
  using assms by auto

lemma a_person_can_reach_the_end_infallibly_by_a_means_that_the_person_freely_executes:
  fixes person :: "'person"
    and predestined attains :: "'person \<Rightarrow> bool"
    and meansOf :: "'person \<Rightarrow> 'kind"
    and prescribed free :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "predestined person"
    "\<forall> x. predestined x \<longrightarrow> attains x"
    "\<forall> x. predestined x \<longrightarrow> prescribed x (meansOf x)"
    "\<forall> x f. prescribed x f \<longrightarrow> free x f"
  shows "attains person \<and> \<not> (\<forall> f. \<not> free person f)"
  using infallible_order_and_free_execution[where predestined=predestined and attains=attains and meansOf=meansOf and chosenThrough=prescribed and actsFreely=free, OF assms(2-4)] assms(1) by blast

lemma the_defeasibility_of_present_merit_does_not_exhibit_a_lost_infallible_allotment:
  fixes person :: "'kind"
    and presentMerit allotted retained losesByFault :: "'kind \<Rightarrow> bool"
  assumes "presentMerit person"
    "losesByFault person"
    "\<forall> x. losesByFault x \<longrightarrow> \<not> retained x"
    "\<forall> x. allotted x \<longrightarrow> retained x"
  shows "\<not> allotted person \<and> \<not> (\<forall> x. presentMerit x \<longrightarrow> allotted x)"
  using assms by auto

lemma a_substitute_can_rejoice_in_the_former_holders_good_work_without_becoming_its_agent:
  fixes former successor :: "'person"
    and work :: "'kind"
    and author :: "'kind \<Rightarrow> 'person"
    and good :: "'kind \<Rightarrow> bool"
    and rejoices :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "author work = former"
    "former \<noteq> successor"
    "good work"
    "\<forall> x. good x \<longrightarrow> rejoices successor x"
  shows "rejoices successor work \<and> author work \<noteq> successor \<and> \<not> (\<forall> x. rejoices successor x \<longrightarrow> author x = successor)"
  proof -
  have n: "author work \<noteq> successor" using assms(1,2) by simp
  show ?thesis using n assms(3,4) by blast
qed

lemma a_possible_loss_of_the_end_can_be_located_outside_the_order_in_which_peter_is_elect:
  fixes actual :: "'kind"
    and elect saved lost :: "'kind \<Rightarrow> bool"
  assumes "elect actual"
    "\<forall> w. elect w \<longrightarrow> saved w"
    "\<exists> w. \<not> saved w"
    "\<forall> w. saved w \<longrightarrow> \<not> lost w"
  shows "(\<exists> w. \<not> saved w \<and> \<not> elect w) \<and> \<not> lost actual \<and> \<not> (\<exists> w. elect w \<and> lost w)"
  using the_foreknowledge_distinction_separates_alternative_loss_from_loss_while_elect[where actual=actual and elect=elect and saved=saved and lost=lost, OF assms] assms(2,4) by blast

lemma immutability_excludes_a_later_revocation_in_the_same_order_without_removing_a_distinct_possible_order:
  fixes actual alternative :: "'person"
    and now :: "'kind"
    and chosen :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "chosen actual now"
    "\<forall> w t v. chosen w t \<longrightarrow> chosen w v"
    "\<not> chosen alternative now"
  shows "\<not> (\<exists> t. \<not> chosen actual t) \<and> \<not> (\<forall> w. chosen w now) \<and> actual \<noteq> alternative"
  proof -
  have h: "(\<forall> t. chosen actual t) \<and> \<not> (\<forall> w. chosen w now)" by (rule given_an_immutable_choice_a_work_remains_willed_throughout_its_order_even_if_another_order_omits_it[OF assms])
  have d: "actual \<noteq> alternative" using assms(1,3) by auto
  show ?thesis using h d by blast
qed

end
