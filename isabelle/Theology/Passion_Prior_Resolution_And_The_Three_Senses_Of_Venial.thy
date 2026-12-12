theory Passion_Prior_Resolution_And_The_Three_Senses_Of_Venial
  imports The_Johannine_Division_And_The_Order_Of_Passion_To_Choice
begin

lemma the_galatian_opposition_of_flesh_and_spirit_would_excuse_every_outward_deed_only_if_it_established_complete_involuntariness_in_each_case:
  fixes passion involuntary excused :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. passion a \<longrightarrow> involuntary a"
    "\<forall> a. involuntary a \<longrightarrow> excused a"
  shows "\<forall> a. passion a \<longrightarrow> excused a"
  using assms by blast

lemma the_inward_impulse_can_oppose_the_persons_wish_without_an_outward_act_while_a_later_deed_can_oppose_a_preceding_resolution:
  fixes resisting yielding :: "'p"
    and prior actual :: "'p \<Rightarrow> 'g"
    and impulse carriesOut :: "'p \<Rightarrow> bool"
  assumes "impulse resisting \<and> \<not> carriesOut resisting"
    "impulse yielding \<and> carriesOut yielding"
    "prior yielding \<noteq> actual yielding"
  shows "((impulse resisting \<and> \<not> carriesOut resisting) \<and> (carriesOut yielding \<and> prior yielding \<noteq> actual yielding)) \<and> \<not> (\<forall> p. impulse p \<longrightarrow> carriesOut p)"
  using assms by blast

lemma a_passion_blocking_particular_application_would_wholly_excuse_if_all_particular_ignorance_were_inculpable:
  fixes agent :: "'a"
    and passion ignorance excused :: "'a \<Rightarrow> bool"
  assumes "passion agent"
    "\<forall> a. passion a \<longrightarrow> ignorance a"
    "\<forall> a. ignorance a \<longrightarrow> excused a"
  shows "excused agent"
  using assms by blast

lemma an_unascertainable_circumstance_and_a_preventable_failure_to_apply_a_known_rule_have_different_relations_to_due_diligence:
  fixes circumstance blocked :: "'a"
    and ignorant preventable excused :: "'a \<Rightarrow> bool"
  assumes "ignorant circumstance \<and> \<not> preventable circumstance"
    "ignorant blocked \<and> preventable blocked"
    "\<forall> a. excused a \<longleftrightarrow> ignorant a \<and> \<not> preventable a"
  shows "(excused circumstance \<and> \<not> excused blocked) \<and> \<not> (\<forall> a. ignorant a \<longrightarrow> excused a)"
  using assms by blast

lemma an_argument_from_severity_of_spiritual_illness_requires_exculpation_to_increase_with_severity_alone:
  fixes body soul :: "'a"
    and graver :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and excused :: "'a \<Rightarrow> bool"
  assumes "excused body"
    "graver soul body"
    "\<forall> a b. graver a b \<longrightarrow> excused b \<longrightarrow> excused a"
  shows "excused soul"
  using assms by blast

lemma whether_the_impairment_was_voluntary_in_its_cause_matters_even_when_both_impairments_are_bodily:
  fixes illness intoxication :: "'a"
    and bodily chosenCause excusedAsUnchosen :: "'a \<Rightarrow> bool"
  assumes "(bodily illness \<and> \<not> chosenCause illness) \<and> (bodily intoxication \<and> chosenCause intoxication)"
    "\<forall> a. excusedAsUnchosen a \<longleftrightarrow> bodily a \<and> \<not> chosenCause a"
  shows "(excusedAsUnchosen illness \<and> \<not> excusedAsUnchosen intoxication) \<and> \<not> (\<forall> a. bodily a \<longrightarrow> excusedAsUnchosen a)"
  using assms by blast

lemma pauls_expression_passions_of_sins_refutes_universal_exculpation_if_it_denotes_a_genuinely_imputable_case:
  fixes deed :: "'a"
    and fromPassion fault whollyExcused :: "'a \<Rightarrow> bool"
  assumes "fromPassion deed \<and> fault deed"
    "\<forall> a. whollyExcused a \<longrightarrow> \<not> fault a"
  shows "\<not> (\<forall> a. fromPassion a \<longrightarrow> whollyExcused a)"
  using assms by blast

lemma total_unwilled_loss_of_rational_use_and_a_partly_resistible_impulse_support_different_judgments_about_the_subsequent_act:
  fixes overwhelmed preventable :: "'a"
    and unchosen total involuntary voluntary culpable couldPrevent neglected :: "'a \<Rightarrow> bool"
  assumes "unchosen overwhelmed"
    "total overwhelmed"
    "\<forall> a. unchosen a \<longrightarrow> total a \<longrightarrow> involuntary a"
    "\<forall> a. involuntary a \<longrightarrow> \<not> voluntary a"
    "\<forall> a. culpable a \<longrightarrow> voluntary a"
    "couldPrevent preventable \<and> neglected preventable"
    "\<forall> a. couldPrevent a \<longrightarrow> neglected a \<longrightarrow> voluntary a"
  shows "(involuntary overwhelmed \<and> \<not> culpable overwhelmed) \<and> (couldPrevent preventable \<and> voluntary preventable)"
proof -
 note n = unwilled_total_loss_of_reason_excuses[where unwilled=unchosen and totalLoss=total and whollyInvoluntary=involuntary and voluntary=voluntary and culpable=culpable and a=overwhelmed, OF assms(1-5)]
 from n assms(1-3,6,7) show ?thesis by blast
qed

lemma calling_weakness_venial_would_exclude_mortal_fault_if_a_ground_for_pardon_and_venial_by_kind_were_interchangeable:
  fixes deed :: "'a"
    and excuseGround venialKind mortal :: "'a \<Rightarrow> bool"
  assumes "excuseGround deed"
    "\<forall> a. excuseGround a \<longrightarrow> venialKind a"
    "\<forall> a. venialKind a \<longrightarrow> \<not> mortal a"
  shows "\<not> mortal deed"
  using assms by blast

lemma venial_by_reason_for_pardon_venial_by_the_event_of_forgiveness_and_venial_by_kind_are_three_distinct_predications:
  fixes grave forgiven idle :: "'a"
    and ground receivesPardon venialKind mortalKind :: "'a \<Rightarrow> bool"
  assumes "ground grave \<and> mortalKind grave"
    "receivesPardon forgiven \<and> mortalKind forgiven"
    "venialKind idle"
    "\<forall> a. venialKind a \<longrightarrow> \<not> mortalKind a"
  shows "((ground grave \<and> \<not> venialKind grave) \<and> (receivesPardon forgiven \<and> \<not> venialKind forgiven)) \<and> (venialKind idle \<and> \<not> mortalKind idle)"
  using assms by blast

lemma the_moral_grade_of_the_causal_impulse_would_bound_the_grade_of_the_result_only_if_both_were_graded_under_the_same_respect:
  fixes passion result :: "'a"
    and mortal :: "'a \<Rightarrow> bool"
    and causes :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "causes passion result"
    "\<not> mortal passion"
    "\<forall> x y. causes x y \<longrightarrow> mortal y \<longrightarrow> mortal x"
  shows "\<not> mortal result"
  using assms by blast

lemma the_impulse_explains_turning_to_a_good_while_aversion_from_the_last_end_accounts_for_mortality:
  fixes impulse deed :: "'a"
    and drawsToGood :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and turnsFromEnd mortal :: "'a \<Rightarrow> bool"
  assumes "drawsToGood impulse deed"
    "\<not> mortal impulse"
    "turnsFromEnd deed"
    "\<forall> a. turnsFromEnd a \<longrightarrow> mortal a"
  shows "(drawsToGood impulse deed \<and> mortal deed) \<and> \<not> (\<forall> x y. drawsToGood x y \<longrightarrow> mortal y \<longrightarrow> mortal x)"
  using assms by blast

lemma passions_interference_would_exclude_aversion_from_god_if_every_interference_completely_extinguished_rational_use:
  fixes deed :: "'a"
    and passionate usesReason mortal :: "'a \<Rightarrow> bool"
  assumes "passionate deed"
    "\<forall> a. passionate a \<longrightarrow> \<not> usesReason a"
    "\<forall> a. mortal a \<longrightarrow> usesReason a"
  shows "\<not> mortal deed"
  using assms by blast

lemma total_loss_of_reason_excludes_both_mortal_and_venial_personal_fault_while_partial_impediment_can_leave_free_choice:
  fixes total limited :: "'a"
    and usesReason passion mortal venial :: "'a \<Rightarrow> bool"
  assumes "\<not> usesReason total"
    "passion limited \<and> usesReason limited"
    "\<forall> a. mortal a \<or> venial a \<longrightarrow> usesReason a"
  shows "(\<not> mortal total \<and> \<not> venial total) \<and> (passion limited \<and> usesReason limited) \<and> \<not> (\<forall> a. passion a \<longrightarrow> \<not> usesReason a)"
  using assms by blast

lemma the_fruit_for_death_in_pauls_account_gives_an_instance_of_mortal_fault_under_a_passion_in_theological_usage:
  fixes deed :: "'a"
    and passionate bearsDeath mortal :: "'a \<Rightarrow> bool"
  assumes "passionate deed \<and> bearsDeath deed"
    "\<forall> a. bearsDeath a \<longrightarrow> mortal a"
  shows "(\<exists> a. passionate a \<and> mortal a) \<and> \<not> (\<forall> a. passionate a \<longrightarrow> \<not> mortal a)"
  using assms by blast

lemma an_opportunity_for_deliberation_between_a_passions_onset_and_consent_can_make_mortal_choice_possible_when_the_object_opposes_the_last_end:
  fixes deed :: "'a"
    and passion grave opportunity usesChance deliberates consents mortal :: "'a \<Rightarrow> bool"
  assumes "passion deed"
    "grave deed \<and> opportunity deed \<and> usesChance deed"
    "\<forall> a. opportunity a \<longrightarrow> usesChance a \<longrightarrow> deliberates a"
    "consents deed"
    "\<forall> a. grave a \<longrightarrow> deliberates a \<longrightarrow> consents a \<longrightarrow> mortal a"
  shows "(\<exists> a. passion a \<and> mortal a) \<and> \<not> (\<forall> a. passion a \<longrightarrow> \<not> mortal a)"
proof -
 have facts: "grave deed \<and> deliberates deed \<and> consents deed" using assms(2-4) by blast
 note e = passion_can_coexist_with_deliberate_mortal_choice[where passion=passion and graveMatter=grave and deliberates=deliberates and consents=consents and mortal=mortal and a=deed, OF assms(1) facts assms(5)]
 from e show ?thesis by blast
qed

end
