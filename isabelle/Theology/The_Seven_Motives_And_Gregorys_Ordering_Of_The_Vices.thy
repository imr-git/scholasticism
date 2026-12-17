theory The_Seven_Motives_And_Gregorys_Ordering_Of_The_Vices
  imports The_Four_Principal_Passions A_Head_As_An_Origin_And_As_An_End_That_Directs
begin

datatype motive84 = Acclaim84 | Sustenance84 | Propagation84 | Possessions84 | OwnBurden84 | RivalGood84 | Retaliation84
datatype chief_vice84 = Vainglory84 | Gluttony84 | Lust84 | Avarice84 | Sloth84 | Envy84 | Anger84
fun by_motive84 :: "motive84 \<Rightarrow> chief_vice84" where
  "by_motive84 Acclaim84 = Vainglory84" | "by_motive84 Sustenance84 = Gluttony84"
| "by_motive84 Propagation84 = Lust84" | "by_motive84 Possessions84 = Avarice84"
| "by_motive84 OwnBurden84 = Sloth84" | "by_motive84 RivalGood84 = Envy84"
| "by_motive84 Retaliation84 = Anger84"
fun motive_of84 :: "chief_vice84 \<Rightarrow> motive84" where
  "motive_of84 Vainglory84 = Acclaim84" | "motive_of84 Gluttony84 = Sustenance84"
| "motive_of84 Lust84 = Propagation84" | "motive_of84 Avarice84 = Possessions84"
| "motive_of84 Sloth84 = OwnBurden84" | "motive_of84 Envy84 = RivalGood84" | "motive_of84 Anger84 = Retaliation84"


lemma deriving_the_number_of_chief_vices_from_four_cardinal_virtues_requires_coverage_and_uniqueness_of_their_opposites:
  fixes prudence justice fortitude temperance :: "'h"
    and opposite :: "'h \<Rightarrow> 'v"
    and listed :: "'v \<Rightarrow> bool"
  assumes "\<forall> v. listed v \<longrightarrow> (\<exists> h. (h = prudence \<or> h = justice \<or> h = fortitude \<or> h = temperance) \<and> opposite h = v)"
  shows "\<forall> v. listed v \<longrightarrow> v = opposite prudence \<or> v = opposite justice \<or> v = opposite fortitude \<or> v = opposite temperance"
  using assms by blast

lemma ordering_virtue_by_reason_and_classifying_vice_by_desired_mutable_objects_can_distinguish_two_vices_under_one_rational_norm:
  fixes foodAct moneyAct :: "'a"
    and food property :: "'g"
    and reason :: "'n"
    and objectOf :: "'a \<Rightarrow> 'g"
    and normOf :: "'a \<Rightarrow> 'n"
  assumes "objectOf foodAct = food \<and> objectOf moneyAct = property"
    "food \<noteq> property"
    "normOf foodAct = reason \<and> normOf moneyAct = reason"
  shows "(normOf foodAct = normOf moneyAct \<and> objectOf foodAct \<noteq> objectOf moneyAct) \<and> \<not> (\<forall> a b. normOf a = normOf b \<longrightarrow> objectOf a = objectOf b)"
  using assms by metis

lemma hope_and_fear_satisfy_the_prior_definition_of_principal_passions_even_though_neither_names_a_member_of_the_list_of_vices:
  fixes hopeName fearName :: "'p"
    and onList :: "'p \<Rightarrow> bool"
  assumes "\<not> onList hopeName \<and> \<not> onList fearName"
  shows "((\<exists> v t. principal v t = Hope) \<and> (\<exists> v t. principal v t = Fear)) \<and> \<not> onList hopeName \<and> \<not> onList fearName"
proof -
 have h: "\<exists>v t. principal v t = Hope" by (subst the_four_headings_distinguish_repose_from_completion_within_appetitive_movement, simp)
 have f: "\<exists>v t. principal v t = Fear" by (subst the_four_headings_distinguish_repose_from_completion_within_appetitive_movement, simp)
 from h f assms show ?thesis by blast
qed

lemma a_future_good_or_evil_can_be_an_intermediate_object_while_the_appetitive_movement_terminates_in_pleasure_or_sorrow:
  fixes hope fear joy sorrow :: "'p"
    and movesToward endpointOf :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and repose :: "'p \<Rightarrow> bool"
  assumes "movesToward hope joy \<and> movesToward fear sorrow"
    "repose joy \<and> repose sorrow"
    "\<forall> x y. movesToward x y \<longrightarrow> repose y \<longrightarrow> endpointOf y x"
  shows "endpointOf joy hope \<and> endpointOf sorrow fear"
  using assms by blast

lemma excluding_anger_as_a_capital_vice_would_follow_if_the_rank_of_every_vice_required_the_same_rank_in_its_corresponding_passion:
  fixes angerVice :: "'v"
    and capital :: "'v \<Rightarrow> bool"
  assumes "capital angerVice \<longrightarrow> (\<exists> v t. principal v t = Anger)"
  shows "\<not> capital angerVice"
proof -
 have n: "\<not> (\<exists>v t. principal v t = Anger)" by (subst the_four_headings_distinguish_repose_from_completion_within_appetitive_movement, simp)
 from n assms show ?thesis by blast
qed

lemma the_appearance_of_justice_can_distinguish_retaliatory_anger_from_quiet_envy_even_when_both_respond_to_anothers_good:
  fixes angry envious :: "'a"
    and concernsOther apparentJustice seeksRedress :: "'a \<Rightarrow> bool"
  assumes "concernsOther angry \<and> concernsOther envious"
    "apparentJustice angry"
    "\<forall> a. apparentJustice a \<longrightarrow> seeksRedress a"
    "\<not> seeksRedress envious"
  shows "(concernsOther angry \<and> concernsOther envious) \<and> (seeksRedress angry \<and> \<not> seeksRedress envious) \<and> angry \<noteq> envious"
  using assms by blast

lemma including_both_roots_in_the_seven_would_follow_only_if_initial_status_in_either_order_were_sufficient_for_membership:
  fixes greed pride :: "'v"
    and beginning listed :: "'v \<Rightarrow> bool"
  assumes "beginning greed \<and> beginning pride"
    "listed greed"
    "\<forall> x y. beginning x \<longrightarrow> beginning y \<longrightarrow> listed x \<longrightarrow> listed y"
  shows "listed pride"
  using assms by blast

lemma the_universal_end_can_stand_above_the_list_while_one_specific_end_on_the_list_also_supplies_resources_for_execution:
  fixes pride greed :: "'v"
    and universalAim particularAim providesMeans listed :: "'v \<Rightarrow> bool"
  assumes "universalAim pride \<and> particularAim greed"
    "\<forall> v. universalAim v \<longrightarrow> \<not> listed v"
    "\<forall> v. particularAim v \<longrightarrow> listed v"
    "providesMeans greed"
  shows "(\<not> listed pride \<and> listed greed \<and> providesMeans greed) \<and> pride \<noteq> greed"
  using assms by blast

lemma a_fault_from_ignorance_or_a_good_further_intention_would_refute_an_exceptionless_list_if_it_lacked_every_capital_origin:
  fixes mistake alms :: "'a"
    and fault fromCapital goodFurtherEnd :: "'a \<Rightarrow> bool"
  assumes "fault mistake \<and> \<not> fromCapital mistake"
    "goodFurtherEnd alms \<and> fault alms"
  shows "(goodFurtherEnd alms \<and> fault alms) \<and> \<not> (\<forall> a. fault a \<longrightarrow> fromCapital a)"
  using assms by blast

lemma giving_alms_as_a_further_intention_cannot_justify_a_wrongful_means_and_negligent_ignorance_can_be_traced_to_the_difficulty_of_learning:
  fixes choice :: "'a"
    and aimsAtGood wrongMeans justified neglectsStudy avoidsBurden fromSloth :: "'a \<Rightarrow> bool"
  assumes "aimsAtGood choice \<and> wrongMeans choice"
    "\<forall> a. wrongMeans a \<longrightarrow> \<not> justified a"
    "neglectsStudy choice"
    "\<forall> a. neglectsStudy a \<longrightarrow> avoidsBurden a"
    "\<forall> a. avoidsBurden a \<longrightarrow> fromSloth a"
  shows "(aimsAtGood choice \<and> \<not> justified choice \<and> fromSloth choice) \<and> \<not> (\<forall> a. aimsAtGood a \<longrightarrow> justified a)"
  using assms by blast

lemma each_of_the_seven_entries_in_the_gregorian_list_is_represented_once_under_the_articles_classification_by_motive:
  shows "\<exists>!m. by_motive84 m = v"
proof (rule ex1I[of _ "motive_of84 v"])
 show "by_motive84 (motive_of84 v) = v" by (cases v) simp_all
next
 fix m assume h: "by_motive84 m = v"
 have "motive_of84 (by_motive84 m) = m" by (cases m) simp_all
 with h show "m = motive_of84 v" by simp
qed

lemma the_direct_choices_of_acclaim_bodily_or_external_goods_and_the_three_responses_to_difficulty_yield_seven_different_explanatory_ends:
  fixes caseAct :: "'a"
    and own quiet retaliatory sloth envy anger :: "'a \<Rightarrow> bool"
  assumes "own caseAct \<or> quiet caseAct \<or> retaliatory caseAct"
    "\<forall> a. own a \<longrightarrow> sloth a"
    "\<forall> a. quiet a \<longrightarrow> envy a"
    "\<forall> a. retaliatory a \<longrightarrow> anger a"
  shows "((by_motive84 Acclaim84 = Vainglory84 \<and> by_motive84 Sustenance84 = Gluttony84) \<and> (by_motive84 Propagation84 = Lust84 \<and> by_motive84 Possessions84 = Avarice84)) \<and> (sloth caseAct \<or> envy caseAct \<or> anger caseAct)"
proof -
 note r = sorrow_at_goods_can_take_three_different_directions[where ownDifficult=own and neighborQuiet=quiet and neighborVindictive=retaliatory and sloth=sloth and envy=envy and anger=anger and a=caseAct, OF assms]
 from r show ?thesis by simp
qed

end
