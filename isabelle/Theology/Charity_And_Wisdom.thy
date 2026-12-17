theory Charity_And_Wisdom
  imports Charity_Precepts
begin

lemma disclosure_by_the_spirit_supplies_a_highest_cause_for_judgment:
  fixes above :: "'c \<Rightarrow> 'c \<Rightarrow> bool"
    and god :: "'c" and disclosed judgedBy :: "'c \<Rightarrow> bool"
  assumes "\<And>c. above god c" "disclosed god" "\<And>c. disclosed c \<Longrightarrow> judgedBy c"
  shows "\<exists>c. judgedBy c \<and> (\<forall>other. above c other)"
  using assms by (rule wisdom_from_the_highest_cause)

lemma love_can_cause_a_connatural_judgment_whose_act_is_intellectual:
  fixes lovesGod hasAffinity judgesThroughAffinity :: "'a \<Rightarrow> bool"
    and person :: "'a"
  assumes "lovesGod person"
    "\<forall> p. lovesGod p \<longrightarrow> hasAffinity p"
    "\<forall> p. hasAffinity p \<longrightarrow> judgesThroughAffinity p"
  shows "hasAffinity person \<and> judgesThroughAffinity person"
  using assms by blast

lemma wisdom_can_direct_a_human_act_by_a_divine_rule:
  fixes contemplates :: "'r \<Rightarrow> bool"
    and appliesTo directs :: "'r \<Rightarrow> 'a \<Rightarrow> bool"
    and ruleOfLife :: "'r"
    and deed :: "'a"
  assumes "contemplates ruleOfLife"
    "appliesTo ruleOfLife deed"
    "\<forall> r a. contemplates r \<longrightarrow> appliesTo r a \<longrightarrow> directs r a"
  shows "\<exists> r. contemplates r \<and> directs r deed"
  using assms by blast

lemma a_judgment_requiring_charitable_affinity_is_incompatible_with_loss_of_charity:
  fixes wisdom affinity charity mortalFault :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "wisdom person"
    "\<forall> p. wisdom p \<longrightarrow> affinity p"
    "\<forall> p. affinity p \<longrightarrow> charity p"
    "\<forall> p. mortalFault p \<longrightarrow> \<not> charity p"
  shows "\<not> mortalFault person"
  using assms by blast

lemma wisdom_sufficient_for_ones_salvation_is_distinct_from_a_teaching_gift:
  fixes sufficientJudgment teachesMysteries :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "sufficientJudgment person"
    "\<not> teachesMysteries person"
  shows "\<not> (\<forall> p. sufficientJudgment p \<longrightarrow> teachesMysteries p)"
  using assms by blast

lemma wisdom_can_contribute_to_peace_by_bringing_acts_under_due_order:
  fixes wise :: "'p \<Rightarrow> bool"
    and restoresOrder makesPeace :: "'p \<Rightarrow> 's \<Rightarrow> bool"
    and person :: "'p"
    and situation :: "'s"
  assumes "wise person"
    "restoresOrder person situation"
    "\<forall> p s. wise p \<longrightarrow> restoresOrder p s \<longrightarrow> makesPeace p s"
  shows "makesPeace person situation"
  using assms by blast

end
