theory Aquinas_WhatAHeavenlyTeacherSharesAndWhatItsPupilReceives
  imports Aquinas_TheEarthlyTeacherAndTheDirectionOfAngelicIllumination Lombard_Bodies_And_Orders_Arguments Lombard_Missions_And_Guardians_Arguments
begin

lemma the_greater_unity_of_a_conception_implies_greater_scope_only_if_scope_and_mode_increase_together:
  fixes higher lower :: "'knower"
    and mode :: "'knower \<Rightarrow> nat"
    and knows :: "'knower \<Rightarrow> 'truth \<Rightarrow> bool"
  assumes "mode lower < mode higher"
    "\<forall> t. knows higher t \<longleftrightarrow> knows lower t"
  shows "mode higher \<noteq> mode lower \<and> \<not> (\<exists> t. knows higher t \<and> \<not> knows lower t)"
  using assms by (metis less_irrefl)

lemma the_two_histories_reported_by_lombard_distinguish_an_advance_herald_from_a_later_recipient_of_the_completed_news:
  fixes herald lower :: "'angel"
    and informed fullBefore fullAfter :: "'angel \<Rightarrow> bool"
  assumes "informed herald"
    "\<not> fullBefore herald"
    "\<not> informed lower"
    "\<forall> a. fullBefore a \<longrightarrow> informed a"
    "\<forall> a. fullAfter a"
  shows "(\<exists> a. informed a \<and> \<not> fullBefore a \<and> fullAfter a) \<and> (\<exists> a. \<not> informed a \<and> \<not> fullBefore a \<and> fullAfter a) \<and> herald \<noteq> lower"
  using the_heralds_partial_advance_disclosure_and_the_other_angels_later_discovery_can_both_end_in_full_knowledge_of_the_event[where herald=herald and lower=lower and informed=informed and completeBefore=fullBefore and completeAfter=fullAfter, OF assms] by blast

lemma a_request_to_identify_the_king_or_explain_his_garments_need_not_express_ignorance_of_everything_about_him:
  fixes event manner :: "'truth"
    and divine disclosed known announces :: "'truth \<Rightarrow> bool"
  assumes "disclosed event"
    "\<not> disclosed manner"
    "divine manner"
    "\<forall> p. known p \<longleftrightarrow> disclosed p"
    "\<forall> p. known p \<longrightarrow> announces p"
  shows "(known event \<and> announces event) \<and> \<not> known manner \<and> event \<noteq> manner"
  using an_angel_can_be_commissioned_to_announce_the_incarnation_without_knowing_every_particular_of_its_manner[where event=event and manner=manner and divine=divine and disclosed=disclosed and known=known and announce=announces, OF assms] .

lemma passing_on_everything_currently_known_exhausts_future_instruction_only_if_the_teacher_receives_nothing_new:
  fixes fresh :: "'truth"
    and before afterward passed :: "'truth \<Rightarrow> bool"
  assumes "\<forall> t. before t \<longrightarrow> passed t"
    "afterward fresh"
    "\<not> before fresh"
  shows "(\<forall> t. before t \<longrightarrow> passed t) \<and> (\<exists> t. afterward t \<and> \<not> before t) \<and> \<not> (\<forall> t. afterward t \<longrightarrow> before t)"
  using assms by blast

lemma the_knowledge_that_names_the_cherubim_need_not_be_their_exclusive_possession:
  fixes cherub seraph :: "'choir"
    and knowledge :: "'gift"
    and has namedFor :: "'choir \<Rightarrow> 'gift \<Rightarrow> bool"
  assumes "namedFor cherub knowledge"
    "has seraph knowledge"
    "seraph \<noteq> cherub"
  shows "namedFor cherub knowledge \<and> \<not> (\<forall> a. has a knowledge \<longrightarrow> a = cherub)"
  using a_gift_that_names_one_order_can_belong_to_another_order[where cherub=cherub and seraph=seraph and knowledge=knowledge and has=has and namedFor=namedFor, OF assms] .

lemma an_office_held_through_anothers_charity_may_remain_unavailable_as_ones_own_office_in_gregorys_homily:
  fixes ruler fellow :: "'order"
    and office :: "'gift"
    and owns shares :: "'order \<Rightarrow> 'gift \<Rightarrow> bool"
    and loves :: "'order \<Rightarrow> 'order \<Rightarrow> bool"
  assumes "owns ruler office \<and> \<not> owns fellow office"
    "loves fellow ruler"
    "\<forall> a b g. loves a b \<longrightarrow> owns b g \<longrightarrow> shares a g"
  shows "(shares fellow office \<and> \<not> owns fellow office) \<and> \<not> (\<forall> a g. shares a g \<longrightarrow> owns a g)"
  using assms by blast

lemma one_pupils_receipt_of_every_truth_shared_by_the_teacher_can_leave_the_teacher_superior_in_the_manner_of_understanding:
  fixes master pupil :: "'angel"
    and receives shares learns :: "'angel \<Rightarrow> 'truth \<Rightarrow> bool"
    and clearer :: "'angel \<Rightarrow> 'angel \<Rightarrow> bool"
  assumes "\<forall> a t. receives a t \<longrightarrow> shares a t"
    "\<forall> t. shares master t \<longrightarrow> learns pupil t"
    "clearer master pupil"
    "\<exists> t. receives master t"
  shows "(\<forall> t. receives master t \<longrightarrow> learns pupil t) \<and> (\<exists> t. learns pupil t \<and> clearer master pupil)"
  using shared_truth_and_unequal_intellectual_perfection_are_compatible[where master=master and pupil=pupil and receivesFromGod=receives and communicates=shares and learns=learns and clearer=clearer] assms by blast

lemma the_same_truths_can_be_known_in_one_more_unified_conception_and_in_several_particular_conceptions:
  fixes first second :: "'truth"
    and higher lower :: "'truth \<Rightarrow> 'concept"
  assumes "higher first = higher second"
    "lower first \<noteq> lower second"
  shows "first \<noteq> second \<and> (\<exists> x y. higher x = higher y \<and> lower x \<noteq> lower y) \<and> \<not> (\<exists> f. \<forall> x. lower x = f (higher x))"
  using assms by metis

lemma a_genuine_progress_in_the_knowledge_of_the_incarnation_can_begin_from_partial_prior_knowledge_in_the_inferior_angel:
  fixes beforeHigher beforeLower laterLower :: "nat"
  assumes "0 < beforeLower"
    "beforeLower < beforeHigher"
    "beforeLower < laterLower"
  shows "(0 < beforeLower \<and> beforeLower < laterLower) \<and> beforeLower \<noteq> beforeHigher \<and> \<not> (beforeLower < laterLower \<longrightarrow> beforeLower = 0)"
  using assms by auto

lemma future_instruction_can_continue_up_to_judgment_even_when_every_divine_disclosure_received_at_each_earlier_stage_is_shared:
  fixes lastStage :: "nat"
    and receives shares :: "nat \<Rightarrow> 'truth \<Rightarrow> bool"
  assumes "\<forall> n t. receives n t \<longrightarrow> shares n t"
    "\<forall> n. n < lastStage \<longrightarrow> (\<exists> t. receives (n + 1) t \<and> \<not> receives n t)"
  shows "\<forall> n. n < lastStage \<longrightarrow> (\<exists> t. shares (n + 1) t \<and> \<not> receives n t)"
  using assms by blast

end
