theory Aquinas_LoveOfTheEndAndChoiceOfGoodsForItsSake
  imports Aquinas_NaturalLoveAnIntellectualNatureAndThePriorityOfKnowledge
begin

lemma distinguishing_intellectual_from_discursive_love_excludes_angelic_election_only_under_a_universal_requirement_of_inquiry:
  fixes angelic elective inquired :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. angelic x \<longrightarrow> \<not> inquired x"
    "\<forall> x. elective x \<longrightarrow> inquired x"
  shows "\<forall> x. angelic x \<longrightarrow> \<not> elective x"
  using assms by blast

lemma the_natural_mode_of_knowing_an_option_determines_its_mode_of_love_only_if_every_corresponding_mode_is_transferred:
  fixes option :: "'kind"
    and knownNaturally lovedByChoice :: "'kind \<Rightarrow> bool"
  assumes "knownNaturally option"
    "lovedByChoice option"
  shows "\<not> (\<forall> x. knownNaturally x \<longrightarrow> \<not> lovedByChoice x) \<and> \<not> (\<forall> x. lovedByChoice x \<longrightarrow> \<not> knownNaturally x)"
  using assms by blast

lemma an_angelic_love_that_merits_or_demerits_cannot_be_merely_natural_under_the_given_rule_of_imputability:
  fixes act :: "'kind"
    and merelyNatural elective merits demerits :: "'kind \<Rightarrow> bool"
  assumes "merits act \<or> demerits act"
    "\<forall> x. merelyNatural x \<longrightarrow> \<not> merits x \<and> \<not> demerits x"
    "merelyNatural act \<or> elective act"
  shows "elective act \<and> \<not> merelyNatural act"
  using assms by blast

lemma the_end_can_be_first_in_practical_reasoning_and_later_in_the_performance_that_obtains_it:
  fixes endGood means :: "'kind"
    and orderInReason orderInAction :: "'kind \<Rightarrow> nat"
  assumes "orderInReason endGood < orderInReason means"
    "orderInAction means < orderInAction endGood"
  shows "endGood \<noteq> means \<and> \<not> (\<forall> x y. orderInReason x < orderInReason y \<longrightarrow> orderInAction x < orderInAction y)"
  using assms by (metis less_asym less_irrefl)

lemma a_naturally_loved_end_can_ground_the_choice_of_a_means_even_when_the_end_does_not_require_that_one_means:
  fixes angel :: "'person"
    and final first second :: "'kind"
    and naturalEnd chosen :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and toward :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "chosen angel first"
    "\<forall> a m. chosen a m \<longrightarrow> (\<exists> e. naturalEnd a e \<and> toward m e)"
    "\<forall> e. naturalEnd angel e \<longrightarrow> e = final"
    "toward second final \<and> \<not> chosen angel second"
  shows "(naturalEnd angel final \<and> toward first final) \<and> \<not> (\<forall> m. toward m final \<longrightarrow> chosen angel m)"
  proof -
  have c: "\<exists>m. chosen angel m" using assms(1) by blast
  obtain e m where ne: "naturalEnd angel e" and "chosen angel m" and "toward m e" using natural_love_of_the_end_grounds_elective_love[where angel=angel and naturalEnd=naturalEnd and chosenMeans=chosen and toward=toward, OF c assms(2)] by blast
  have actual: "naturalEnd angel final" using ne assms(3) by metis
  have route: "toward first final" using assms(1-3) by metis
  show ?thesis using actual route assms(4) by blast
qed

lemma perfection_of_natural_knowledge_and_the_choice_of_a_subordinate_good_can_coexist_without_making_nature_sufficient_for_supernatural_goods:
  fixes chosenMeans mystery :: "'kind"
    and naturallyAccessible known chosen needsGrace :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. naturallyAccessible x \<longrightarrow> known x"
    "naturallyAccessible chosenMeans \<and> chosen chosenMeans"
    "needsGrace mystery"
    "\<forall> x. needsGrace x \<longrightarrow> \<not> naturallyAccessible x"
  shows "(known chosenMeans \<and> chosen chosenMeans) \<and> \<not> naturallyAccessible mystery \<and> chosenMeans \<noteq> mystery"
  using assms by metis

lemma immediate_practical_judgment_supplies_the_elective_case_excluded_by_the_objectors_definition_of_rational_love:
  fixes human angel :: "'kind"
    and chosen judged uncertain examined :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. chosen x \<longrightarrow> judged x"
    "\<forall> x. judged x \<longrightarrow> uncertain x \<longrightarrow> examined x"
    "chosen human \<and> uncertain human"
    "chosen angel \<and> \<not> examined angel"
  shows "(chosen angel \<and> judged angel) \<and> \<not> (\<forall> x. chosen x \<longrightarrow> examined x)"
  using the_need_for_inquiry_in_an_uncertain_human_choice_leaves_open_choice_on_an_immediate_practical_judgment[where humanCase=human and angelCase=angel and chosen=chosen and judged=judged and uncertain=uncertain and investigated=examined] assms by blast

lemma the_cross_reference_to_the_answer_allows_one_option_both_to_be_known_naturally_and_to_be_chosen_for_the_end:
  fixes option beyond :: "'kind"
    and accessible known chosen graceRequired :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. accessible x \<longrightarrow> known x"
    "accessible option \<and> chosen option"
    "graceRequired beyond"
    "\<forall> x. graceRequired x \<longrightarrow> \<not> accessible x"
  shows "(\<exists> x. accessible x \<and> known x \<and> chosen x) \<and> \<not> accessible beyond"
  using perfection_of_natural_knowledge_and_the_choice_of_a_subordinate_good_can_coexist_without_making_nature_sufficient_for_supernatural_goods[where chosenMeans=option and mystery=beyond and naturallyAccessible=accessible and known=known and chosen=chosen and needsGrace=graceRequired] assms by blast

end
