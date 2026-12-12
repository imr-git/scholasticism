theory Readers_And_Interpreters
  imports Lombard_Conversion_And_Penance
begin

lemma adherence_to_the_same_new_opinion_can_differ_in_the_motive_required_by_the_definition:
  fixes interested deceived :: "'p" and invents follows false_new seeks_gain classified :: "'p \<Rightarrow> bool"
  assumes criterion: "\<forall>p. classified p \<longleftrightarrow> false_new p \<and> seeks_gain p \<and> (invents p \<or> follows p)"
    and opinion: "false_new interested" and motive: "seeks_gain interested" and adheres: "follows interested"
    and other_author: "\<not> invents interested" and assent: "follows deceived \<and> false_new deceived" and no_gain: "\<not> seeks_gain deceived"
  shows "classified interested \<and> \<not> classified deceived \<and> \<not> (\<forall>p. follows p \<and> false_new p \<longrightarrow> classified p)"
proof -
  have positive: "classified interested" by (rule conjunct1[OF following_a_new_false_opinion_for_advantage_satisfies_the_quoted_definition_without_inventing_it[
    where disciple=interested and invents=invents and follows=follows and falseNew=false_new and seeksGain=seeks_gain and underDefinition=classified,
    OF criterion opinion motive adheres other_author]])
  show ?thesis using positive criterion assent no_gain by blast
qed

lemma different_expositions_are_distinguished_by_fabrication_and_charitable_edification:
  fixes flatterer other :: "'r" and fabricates seeks_favor different_sense builds_charity speaks_divine :: "'r \<Rightarrow> bool"
  assumes "fabricates flatterer \<and> seeks_favor flatterer" "different_sense other \<and> builds_charity other"
    "\<And>r. fabricates r \<Longrightarrow> seeks_favor r \<Longrightarrow> \<not> speaks_divine r"
    "\<And>r. different_sense r \<Longrightarrow> builds_charity r \<Longrightarrow> speaks_divine r"
  shows "\<not> speaks_divine flatterer \<and> speaks_divine other \<and> \<not> (\<forall>r. different_sense r \<longrightarrow> \<not> speaks_divine r)" using assms by blast

end
