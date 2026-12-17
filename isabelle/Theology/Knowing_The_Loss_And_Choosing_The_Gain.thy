theory Knowing_The_Loss_And_Choosing_The_Gain
  imports Moral_Malice Passion_Prior_Resolution_And_The_Three_Senses_Of_Venial
begin

lemma proverbs_on_the_error_of_evildoers_excludes_deliberate_malice_only_if_all_practical_error_excludes_knowledge_of_the_wrong:
  fixes wrong errs deliberate :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. wrong a \<longrightarrow> errs a"
    "\<forall> a. errs a \<longrightarrow> \<not> deliberate a"
  shows "\<forall> a. wrong a \<longrightarrow> \<not> deliberate a"
  using assms by blast

lemma recognizing_what_is_wrong_and_choosing_it_as_worth_its_cost_can_coexist:
  fixes chooser :: "'a"
    and knowsWrong acceptsLoss judgesWorthwhile judgesWell :: "'a \<Rightarrow> bool"
  assumes "knowsWrong chooser \<and> acceptsLoss chooser"
    "\<forall> a. acceptsLoss a \<longrightarrow> judgesWorthwhile a"
    "\<forall> a. knowsWrong a \<longrightarrow> judgesWorthwhile a \<longrightarrow> \<not> judgesWell a"
  shows "(knowsWrong chooser \<and> \<not> judgesWell chooser) \<and> \<not> (\<forall> a. \<not> judgesWell a \<longrightarrow> \<not> knowsWrong a)"
  using assms by blast

lemma dionysiuss_rejection_of_intending_evil_as_such_excludes_deliberate_malice_only_if_that_is_its_definition:
  fixes intendsEvilAsSuch malicious :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. \<not> intendsEvilAsSuch a"
    "\<forall> a. malicious a \<longrightarrow> intendsEvilAsSuch a"
  shows "\<not> (\<exists> a. malicious a)"
  using assms by blast

lemma preferring_a_gain_without_the_loss_and_still_choosing_the_gain_with_the_loss_over_forgoing_it_is_consistent:
  fixes withoutLoss withLoss forgo :: "'o"
    and preferred :: "'o \<Rightarrow> 'o \<Rightarrow> bool"
    and incurs :: "'o \<Rightarrow> bool"
  assumes "preferred withoutLoss withLoss \<and> preferred withLoss forgo"
    "\<not> incurs withoutLoss \<and> incurs withLoss"
  shows "(\<exists> x y. preferred x y \<and> \<not> incurs x \<and> incurs y) \<and> (\<exists> x y. preferred x y \<and> incurs x)"
  using assms by blast

lemma a_regress_would_follow_from_demanding_a_distinct_earlier_fault_for_every_deliberate_fault:
  fixes first :: "'a"
    and fault :: "'a \<Rightarrow> bool"
    and precedes :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "fault first \<and> \<not> (\<exists> a. fault a \<and> precedes a first)"
  shows "\<not> (\<forall> a. fault a \<longrightarrow> (\<exists> b. fault b \<and> precedes b a))"
  using assms by blast

lemma the_exterior_act_arising_from_an_interior_choice_and_an_envy_causing_a_later_offense_do_not_make_a_fault_its_own_cause:
  fixes source envy attack :: "'a"
    and fault :: "'a \<Rightarrow> bool"
    and causes :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "causes source envy \<and> causes envy attack"
    "\<not> fault source \<and> fault envy \<and> fault attack"
    "\<forall> a. fault a \<longrightarrow> \<not> causes a envy"
  shows "(\<exists> a b. fault a \<and> fault b \<and> causes a b) \<and> \<not> (\<forall> b. fault b \<longrightarrow> (\<exists> a. fault a \<and> causes a b))"
proof -
 note h = a_first_fault_with_a_cause_other_than_fault_and_a_subsequent_fault_with_a_faulty_cause_can_both_occur[where source=source and first=envy and later=attack and fault=fault and causes=causes, OF assms]
 from h show ?thesis by blast
qed

lemma elihus_description_of_those_who_turn_away_and_will_not_understand_supplies_a_case_of_deliberate_wrong:
  fixes person :: "'p"
    and couldKnow refuses turnsAway sins :: "'p \<Rightarrow> bool"
  assumes "couldKnow person \<and> refuses person \<and> turnsAway person"
    "\<forall> p. turnsAway p \<longrightarrow> sins p"
  shows "(\<exists> p. couldKnow p \<and> refuses p \<and> sins p) \<and> \<not> (\<forall> p. refuses p \<longrightarrow> \<not> couldKnow p)"
  using assms by blast

lemma a_deliberate_ranking_in_favor_of_a_temporal_gain_can_explain_acceptance_of_a_foreseen_spiritual_loss:
  fixes choice :: "'a"
    and temporal spiritual :: "'g"
    and ranks :: "'a \<Rightarrow> 'g \<Rightarrow> 'g \<Rightarrow> bool"
    and accepts knows choosesLoss malicious :: "'a \<Rightarrow> bool"
  assumes "ranks choice temporal spiritual"
    "\<forall> a. ranks a temporal spiritual \<longrightarrow> accepts a"
    "knows choice"
    "\<forall> a. accepts a \<longrightarrow> knows a \<longrightarrow> choosesLoss a"
    "\<forall> a. choosesLoss a \<longrightarrow> malicious a"
  shows "(knows choice \<and> choosesLoss choice \<and> malicious choice) \<and> \<not> (\<forall> a. malicious a \<longrightarrow> \<not> knows a)"
proof -
 have a: "accepts choice" using assms(1,2) by blast
 note m = a_known_spiritual_loss_can_be_chosen_for_a_temporal_gain[where acceptsLoss=accepts and knowsLoss=knows and choosesLoss=choosesLoss and deliberateMalice=malicious and a=choice, OF a assms(3-5)]
 from m a assms(3,4) show ?thesis by blast
qed

lemma the_custom_of_idle_speech_challenges_the_habit_inference_only_if_every_choice_from_habit_is_grave_without_qualification:
  fixes idle :: "'a"
    and fromHabit grave malicious :: "'a \<Rightarrow> bool"
  assumes "fromHabit idle \<and> \<not> grave idle"
    "\<forall> a. malicious a \<longrightarrow> grave a"
  shows "\<not> (\<forall> a. fromHabit a \<longrightarrow> malicious a)"
  using assms by blast

lemma a_habit_of_venial_faults_can_be_disordered_in_a_respect_while_leaving_charity_intact:
  fixes idle :: "'a"
    and limitedDisorder retainsCharity unqualifiedEvil :: "'a \<Rightarrow> bool"
  assumes "limitedDisorder idle \<and> retainsCharity idle"
    "\<forall> a. unqualifiedEvil a \<longrightarrow> \<not> retainsCharity a"
  shows "(limitedDisorder idle \<and> \<not> unqualifiedEvil idle) \<and> \<not> (\<forall> a. limitedDisorder a \<longrightarrow> unqualifiedEvil a)"
  using assms by blast

lemma the_similarity_of_an_earlier_act_and_a_later_habituated_act_would_transfer_the_motive_only_if_similarity_in_kind_sufficed:
  fixes prior later :: "'a"
    and kind :: "'a \<Rightarrow> 'k"
    and malicious :: "'a \<Rightarrow> bool"
  assumes "kind prior = kind later"
    "\<not> malicious prior"
    "\<forall> a b. kind a = kind b \<longrightarrow> malicious b \<longrightarrow> malicious a"
  shows "\<not> malicious later"
  using assms by blast

lemma acts_with_the_same_objective_kind_can_differ_in_whether_the_habit_that_inclines_to_the_object_is_already_formed:
  fixes forming settled :: "'a"
    and kind :: "'a \<Rightarrow> 'k"
    and fromHabit :: "'a \<Rightarrow> bool"
  assumes "kind forming = kind settled"
    "\<not> fromHabit forming \<and> fromHabit settled"
  shows "(kind forming = kind settled \<and> forming \<noteq> settled) \<and> \<not> (\<forall> a b. kind a = kind b \<longrightarrow> fromHabit b \<longrightarrow> fromHabit a)"
  using assms by metis

lemma the_proverb_about_rejoicing_in_wrongdoing_excludes_later_regret_only_if_pleasure_at_completion_persists_indefinitely:
  fixes after :: "'t"
    and enjoys regrets :: "'t \<Rightarrow> bool"
    and malicious :: "bool"
  assumes "regrets after"
    "malicious \<longrightarrow> (\<forall> t. enjoys t)"
    "\<forall> t. enjoys t \<longrightarrow> \<not> regrets t"
  shows "\<not> malicious"
  using assms by blast

lemma present_delight_in_an_act_from_habit_can_be_followed_by_regret_for_the_act_or_for_a_burdensome_consequence:
  fixes during later :: "'t"
    and uses enjoys regretsLoss hatesWrong :: "'t \<Rightarrow> bool"
  assumes "uses during"
    "\<forall> t. uses t \<longrightarrow> enjoys t"
    "regretsLoss later \<and> \<not> hatesWrong later"
  shows "(enjoys during \<and> regretsLoss later) \<and> \<not> (\<forall> t. regretsLoss t \<longrightarrow> hatesWrong t)"
  using assms by blast

lemma a_characteristic_object_that_appears_choiceworthy_because_of_a_vicious_habit_can_be_chosen_from_that_habit:
  fixes choice :: "'a"
    and exercised congenial choosesEvil malicious :: "'a \<Rightarrow> bool"
  assumes "exercised choice"
    "\<forall> a. exercised a \<longrightarrow> congenial a"
    "\<forall> a. exercised a \<longrightarrow> congenial a \<longrightarrow> choosesEvil a"
    "\<forall> a. choosesEvil a \<longrightarrow> malicious a"
  shows "congenial choice \<and> malicious choice"
  using assms by blast

lemma possessing_a_vicious_habit_during_an_act_and_acting_from_its_inclination_have_different_consequences:
  fixes exercised unused :: "'a"
    and possesses uses congenial acceptsLoss malicious rightAct :: "'a \<Rightarrow> bool"
  assumes "(possesses exercised \<and> uses exercised) \<and> (possesses unused \<and> rightAct unused)"
    "\<forall> a. uses a \<longrightarrow> congenial a"
    "\<forall> a. congenial a \<longrightarrow> acceptsLoss a"
    "\<forall> a. acceptsLoss a \<longrightarrow> malicious a"
    "\<forall> a. rightAct a \<longrightarrow> \<not> malicious a"
  shows "(malicious exercised \<and> \<not> malicious unused) \<and> \<not> (\<forall> a. possesses a \<longrightarrow> malicious a)"
proof -
 have u: "uses exercised" using assms(1) by blast
 note m = acting_from_a_vicious_habit_is_a_choice_of_its_congenial_good[where usesViciousHabit=uses and congenialChoice=congenial and acceptsLoss=acceptsLoss and malicious=malicious and a=exercised, OF u assms(2-4)]
 from m assms(1,5) show ?thesis by blast
qed

end
