theory Knowing_The_Father_And_The_Son_And_Judging_An_Unfinished_Life
  imports Exercise_And_Continuity
begin

lemma the_johannine_description_mentions_the_one_addressed_and_the_one_sent:
  fixes lives eternal knowsFather knowsSent :: "'p \<Rightarrow> bool"
  assumes verse: "\<And>p. eternal p \<longleftrightarrow> knowsFather p \<and> knowsSent p"
    and incomplete: "\<exists>p. lives p \<and> knowsFather p \<and> \<not> knowsSent p"
  shows "(\<forall>p. eternal p \<longrightarrow> knowsFather p \<and> knowsSent p) \<and>
    (\<exists>p. lives p \<and> \<not> eternal p) \<and> \<not> (\<forall>p. knowsFather p \<longrightarrow> eternal p)"
proof -
  have gap: "\<exists>p. lives p \<and> \<not> (knowsFather p \<and> knowsSent p)" using incomplete by blast
  have prior: "(\<forall>p. eternal p \<longrightarrow> knowsFather p \<and> knowsSent p) \<and> (\<exists>p. lives p \<and> \<not> eternal p)"
    by (rule johannine_knowledge_distinguishes_eternal_life_from_bare_living[OF verse gap])
  show ?thesis using prior incomplete by blast
qed

lemma agreement_so_far_leaves_open_aristotles_condition_about_a_complete_life:
  fixes present :: nat
  shows "\<exists>steady changed :: nat \<Rightarrow> bool.
    (\<forall>t. t \<le> present \<longrightarrow> (steady t \<longleftrightarrow> changed t)) \<and> (\<forall>t. steady t) \<and>
    (\<exists>t. present < t \<and> \<not> changed t)"
  apply (rule exI[where x="\<lambda>_. True"], rule exI[where x="\<lambda>t. t \<le> present"])
  using lessI[of present] by auto

end
