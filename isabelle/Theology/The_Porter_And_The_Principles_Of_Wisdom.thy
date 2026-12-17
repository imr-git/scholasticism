theory The_Porter_And_The_Principles_Of_Wisdom
  imports Moral_Virtue_Comparisons
begin

lemma directing_access_to_a_study_does_not_settle_its_judgments:
  "\<exists>(directsAccess :: bool \<Rightarrow> bool \<Rightarrow> bool) (judgesObject :: bool \<Rightarrow> bool \<Rightarrow> bool).
    directsAccess False True \<and> judgesObject True False \<and> \<not> judgesObject False True"
  by (rule exI[where x="\<lambda>a b. a=False \<and> b=True"], rule exI[where x="\<lambda>a b. a=True \<and> b=False"], simp)

lemma the_highest_cause_supplies_a_rule_of_judgment_in_every_subordinate_field:
  fixes objectOf :: "'h \<Rightarrow> 'c" and higher :: "'c \<Rightarrow> 'c \<Rightarrow> bool" and judges :: "'h \<Rightarrow> 'h \<Rightarrow> bool"
  assumes highest: "\<And>h. subordinate h \<Longrightarrow> higher (objectOf wisdom) (objectOf h)"
    and causal: "\<forall>x y. higher (objectOf x) (objectOf y) \<longrightarrow> judges x y"
  shows "\<forall>h. subordinate h \<longrightarrow> judges wisdom h"
proof (intro allI impI)
  fix h assume field: "subordinate h"
  show "judges wisdom h" by (rule wisdom_judges_by_the_highest_cause[
    where objectOf=objectOf and higher=higher and governs=judges and wisdom=wisdom and lowerScience=h,
    OF highest[OF field] causal])
qed

lemma present_wisdom_can_begin_the_end_while_prudence_directs_the_means:
  assumes "takesEnd contemplation" "\<And>a. takesEnd a \<Longrightarrow> participates a"
    "\<And>a. fullHappiness a \<Longrightarrow> complete a" "\<not> complete contemplation" "ordersMeans prudence"
  shows "(participates contemplation \<and> \<not> fullHappiness contemplation) \<and> ordersMeans prudence"
  using assms by blast

definition knowledge_preferred :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "knowledge_preferred h c other otherC = (other < h \<or> (other = h \<and> otherC < c))"

lemma higher_subjects_and_equal_subjects_require_two_distinct_comparisons:
  "(\<forall>s more less. knowledge_preferred s more s less \<longleftrightarrow> less < more) \<and>
    (\<forall>hi lo less more. lo < hi \<longrightarrow> knowledge_preferred hi less lo more) \<and>
    (knowledge_preferred 2 1 1 3 \<and> \<not> knowledge_preferred 1 3 2 1)"
  unfolding knowledge_preferred_def by simp

lemma a_positive_remainder_exhibits_the_principle_that_the_whole_exceeds_its_proper_part:
  fixes part remainder :: nat
  assumes "0 < remainder"
  shows "part < part + remainder \<and> \<not> (part + remainder \<le> part)"
  using assms by simp

lemma grasp_of_terms_allows_wisdom_to_defend_a_principle_it_also_uses:
  assumes "uses principle" "\<And>t. termOf principle t \<Longrightarrow> termInDomainOfEffect highest t"
    "\<And>t. termInDomainOfEffect highest t \<Longrightarrow> understands t"
    "\<And>p. (\<And>t. termOf p t \<Longrightarrow> understands t) \<Longrightarrow> defends p"
  shows "uses principle \<and> defends principle"
  using assms by blast

lemma ranking_prudence_above_wisdom_would_make_its_human_object_at_least_as_high_as_every_object:
  fixes rank :: "'o \<Rightarrow> nat" and object :: "'h \<Rightarrow> 'o"
    and above :: "'h \<Rightarrow> 'h \<Rightarrow> bool"
  assumes practical: "object prudence = human" and highest: "\<And>x. rank x \<le> rank (object wisdom)"
    and byObject: "\<And>a b. above a b \<Longrightarrow> rank (object b) \<le> rank (object a)"
  shows "(above prudence wisdom \<longrightarrow> (\<forall>x. rank x \<le> rank human)) \<and>
    ((\<exists>x. rank human < rank x) \<longrightarrow> \<not> above prudence wisdom)"
proof -
  have necessary: "above prudence wisdom \<Longrightarrow> rank x \<le> rank human" for x
    using highest[of x] byObject[of prudence wisdom] practical by auto
  show ?thesis using necessary by (metis not_less)
qed

end
