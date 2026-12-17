theory Aquinas_DanielAndTheGroundsPresentedByTwoAdvocates
  imports Aquinas_TheGuardiansWillAndTheTwoGroundsOfferedForAFall
begin

lemma the_peace_spoken_of_in_job_excludes_discord_of_wills_if_combat_is_taken_in_that_sense:
  fixes first second :: "'agent"
    and atPeace discord contend :: "'agent \<Rightarrow> 'agent \<Rightarrow> bool"
  assumes "atPeace first second"
    "\<forall> x y. atPeace x y \<longrightarrow> \<not> discord x y"
    "\<forall> x y. contend x y \<longrightarrow> discord x y"
  shows "\<not> discord first second \<and> \<not> contend first second"
  using assms by blast

lemma charity_and_just_precedence_exclude_rivalry_over_the_final_decision_without_suppressing_disclosure_of_an_adverse_claim:
  fixes first second :: "'agent"
    and judge :: "'court"
    and accepts :: "'agent \<Rightarrow> 'court \<Rightarrow> bool"
    and usurps submitsGround :: "'agent \<Rightarrow> bool"
  assumes "accepts first judge \<and> accepts second judge"
    "\<forall> a. accepts a judge \<longrightarrow> \<not> usurps a"
    "submitsGround first \<and> submitsGround second"
  shows "(\<not> usurps first \<and> \<not> usurps second \<and> submitsGround first \<and> submitsGround second) \<and> \<not> (\<forall> a. submitsGround a \<longrightarrow> usurps a)"
  using assms by blast

lemma defending_a_cause_known_to_be_unjust_would_be_wrong_even_if_submitting_evidence_prior_to_the_decision_is_permitted:
  fixes right wrong :: "'claim"
    and presented endorsed just :: "'claim \<Rightarrow> bool"
  assumes "just right \<and> \<not> just wrong"
    "presented right \<and> presented wrong"
    "\<forall> c. endorsed c \<longrightarrow> just c"
  shows "(presented wrong \<and> \<not> endorsed wrong) \<and> right \<noteq> wrong \<and> \<not> (\<forall> c. presented c \<longrightarrow> endorsed c)"
  using assms by metis

lemma daniels_twenty_one_days_of_resistance_establish_resistance_between_good_guardians_only_with_the_interpretation_of_the_persian_princes_office:
  fixes persian gabriel :: "'agent"
    and protectedKingdom good :: "'agent \<Rightarrow> bool"
    and resists :: "'agent \<Rightarrow> 'agent \<Rightarrow> nat \<Rightarrow> bool"
  assumes "resists persian gabriel 21"
    "protectedKingdom persian"
    "\<forall> x. protectedKingdom x \<longrightarrow> good x"
    "good gabriel"
    "\<forall> a t. \<not> resists a a t"
  shows "(\<exists> x y. good x \<and> good y \<and> x \<noteq> y \<and> resists x y 21) \<and> good persian"
  using assms by metis

lemma citing_a_peoples_sins_against_immediate_release_and_causing_those_sins_are_distinct_roles:
  fixes advocate tempter :: "'agent"
    and lapse :: "'fault"
    and cites induced :: "'agent \<Rightarrow> 'fault \<Rightarrow> bool"
  assumes "cites advocate lapse \<and> \<not> induced advocate lapse"
    "induced tempter lapse"
  shows "(cites advocate lapse \<and> induced tempter lapse \<and> advocate \<noteq> tempter) \<and> \<not> (\<forall> a f. cites a f \<longrightarrow> induced a f)"
  using assms by metis

lemma the_prayers_for_release_and_the_remaining_claim_for_captivity_can_be_presented_by_angels_who_agree_on_the_judge:
  fixes first second :: "'agent"
    and endOf petition :: "'agent \<Rightarrow> 'ground"
    and verdict :: "'ground"
    and counsels :: "'agent \<Rightarrow> bool"
  assumes "endOf first = verdict \<and> endOf second = verdict"
    "petition first \<noteq> petition second"
    "\<forall> a. endOf a = verdict \<longrightarrow> counsels a"
  shows "(endOf first = endOf second \<and> petition first \<noteq> petition second) \<and> counsels first \<and> counsels second \<and> first \<noteq> second"
  using opposed_petitions_can_share_the_same_ultimate_object_of_will[where first=first and second=second and ends=endOf and petition=petition and divineJudgment=verdict, OF assms(1,2)] assms by metis

lemma the_same_two_petitioners_can_preserve_concord_accept_just_precedence_and_present_their_reasons_without_approving_injustice:
  fixes first second :: "'agent"
    and ground :: "'agent \<Rightarrow> 'claim"
    and acceptsJudge :: "'agent \<Rightarrow> bool"
    and endorses :: "'agent \<Rightarrow> 'claim \<Rightarrow> bool"
    and unjust :: "'claim \<Rightarrow> bool"
  assumes "acceptsJudge first \<and> acceptsJudge second"
    "ground first \<noteq> ground second"
    "\<forall> a c. acceptsJudge a \<longrightarrow> unjust c \<longrightarrow> \<not> endorses a c"
  shows "(acceptsJudge first \<and> acceptsJudge second \<and> ground first \<noteq> ground second) \<and> (\<forall> c. unjust c \<longrightarrow> \<not> endorses first c \<and> \<not> endorses second c) \<and> first \<noteq> second"
  using assms by metis

end
