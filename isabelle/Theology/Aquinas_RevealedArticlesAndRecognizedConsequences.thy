theory Aquinas_RevealedArticlesAndRecognizedConsequences
  imports Aquinas_FiveNotionsAndTheirDifferentCardinalities
begin

lemma opposite_judgments_in_a_dangerous_subject_guarantee_an_error_without_identifying_who_holds_it:
  fixes affirmation denial :: "'kind"
    and trueOf :: "'kind \<Rightarrow> bool"
  assumes "trueOf denial \<longleftrightarrow> \<not> trueOf affirmation"
  shows "\<not> (trueOf affirmation \<and> trueOf denial) \<and> (\<not> trueOf affirmation \<or> \<not> trueOf denial)"
  using assms by blast

lemma a_ban_on_conflicting_personal_professions_transfers_to_every_notional_dispute_only_if_its_accounts_determine_those_professions:
  fixes debate :: "'kind"
    and notional personal licensed :: "'kind \<Rightarrow> bool"
  assumes "notional debate"
    "\<forall> k. notional k \<longrightarrow> personal k"
    "\<forall> k. personal k \<longrightarrow> \<not> licensed k"
  shows "personal debate \<and> \<not> licensed debate"
  using assms by auto

lemma being_outside_the_list_of_direct_articles_would_leave_a_dispute_open_under_a_direct_articles_only_rule:
  fixes notion :: "'kind"
    and direct openToDispute :: "'kind \<Rightarrow> bool"
  assumes "\<not> direct notion"
    "\<forall> k. \<not> direct k \<longrightarrow> openToDispute k"
  shows "openToDispute notion \<and> \<not> (\<forall> k. openToDispute k \<longrightarrow> direct k)"
  using assms by blast

lemma a_directly_received_article_and_its_contrary_cannot_both_be_retained_consistently:
  fixes article contrary :: "'kind"
    and trueOf received :: "'kind \<Rightarrow> bool"
  assumes "received article"
    "\<forall> k. received k \<longrightarrow> trueOf k"
    "trueOf contrary \<longrightarrow> \<not> trueOf article"
  shows "trueOf article \<and> \<not> trueOf contrary"
  using assms by blast

lemma denying_samuels_parentage_has_an_indirect_consequence_for_the_truth_of_the_scriptural_record:
  fixes genealogy principalArticle :: "'kind"
    and attested trueOf principal :: "'kind \<Rightarrow> bool"
  assumes "attested genealogy"
    "\<forall> k. attested k \<longrightarrow> trueOf k"
    "principal principalArticle \<and> \<not> principal genealogy"
  shows "trueOf genealogy \<and> genealogy \<noteq> principalArticle \<and> (\<not> trueOf genealogy \<longrightarrow> \<not> (\<forall> k. attested k \<longrightarrow> trueOf k))"
  using assms by metis

lemma maintaining_an_opinion_with_its_recognized_consequence_commits_one_to_a_disputed_article_contrary_to_what_is_received:
  fixes opinion consequence doctrine :: "'kind"
    and holds received :: "'kind \<Rightarrow> bool"
    and accepts conflictsWith :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "holds opinion"
    "accepts opinion consequence"
    "received doctrine \<and> conflictsWith consequence doctrine"
    "\<forall> p q. holds p \<longrightarrow> accepts p q \<longrightarrow> holds q"
  shows "(holds consequence \<and> received doctrine \<and> conflictsWith consequence doctrine) \<and> (\<exists> d. holds consequence \<and> received d \<and> conflictsWith consequence d)"
  proof -
  have existsD: "\<exists>d. received d \<and> conflictsWith consequence d" using assms(3) by blast
  note h = recognized_consequences_for_revealed_faith[where holds=holds and received=received and acceptsConsequence=accepts and against=conflictsWith, OF assms(4), rule_format, of opinion consequence]
  show ?thesis using h assms existsD by blast
qed

lemma the_same_proposed_opinion_can_precede_public_clarification_and_later_be_maintained_against_a_known_consequence:
  fixes earlier later :: "'kind"
    and maintains knowsConflict intendsContrary :: "'kind \<Rightarrow> bool"
  assumes "maintains earlier \<and> \<not> knowsConflict earlier \<and> \<not> intendsContrary earlier"
    "maintains later \<and> knowsConflict later"
  shows "(\<not> (maintains earlier \<and> knowsConflict earlier) \<and> (maintains later \<and> knowsConflict later)) \<and> earlier \<noteq> later"
  using assms by auto

end
