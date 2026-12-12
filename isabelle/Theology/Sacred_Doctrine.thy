theory Sacred_Doctrine
  imports Main
begin

text \<open>ST I, q. 1, articles 1 through 10. Each lemma reconstructs a
  central inference of the corresponding article in the Leonine text.\<close>

lemma end_requires_revelation:
  assumes "adequate \<longrightarrow> known" "known \<longrightarrow> reason \<or> revelation" "\<not> reason"
  shows "adequate \<longrightarrow> revelation"
  using assms by blast

lemma science_from_received_principles:
  assumes "\<And>p. principle p \<Longrightarrow> revealed p" "\<And>p. revealed p \<Longrightarrow> known_above p"
    "(\<forall>p. principle p \<longrightarrow> known_above p) \<longrightarrow> science"
  shows "science"
  using assms by blast

lemma unity_by_formal_object:
  assumes "\<And>t. studied t \<Longrightarrow> revealable t" "\<And>t. revealable t \<Longrightarrow> aspect t = divine_light"
    "studied x" "studied y"
  shows "aspect x = aspect y"
  using assms by metis

lemma speculation_and_practice:
  assumes "\<And>t. divine_truth t \<Longrightarrow> revealable t"
    "\<And>t. salvific_action t \<Longrightarrow> revealable t \<and> toward_vision t"
    "\<And>t. revealable t \<Longrightarrow> studied t"
  shows "(\<forall>t. divine_truth t \<longrightarrow> studied t) \<and>
    (\<forall>t. salvific_action t \<longrightarrow> studied t \<and> toward_vision t)"
  using assms by blast

lemma rank_by_certainty_subject_and_end:
  assumes "\<And>s. other s \<Longrightarrow> speculative s \<or> practical s"
    "\<And>s. speculative s \<Longrightarrow> more_certain s \<and> higher_subject s"
    "\<And>s. practical s \<Longrightarrow> ordered_end s"
    "\<And>s. more_certain s \<Longrightarrow> higher_subject s \<Longrightarrow> outranks s"
    "\<And>s. ordered_end s \<Longrightarrow> outranks s"
  shows "\<forall>s. other s \<longrightarrow> outranks s"
  using assms by blast

lemma wisdom_from_the_highest_cause:
  fixes above :: "'cause \<Rightarrow> 'cause \<Rightarrow> bool"
  assumes "\<And>c. above god c" "revealed god" "\<And>c. revealed c \<Longrightarrow> studied_as_cause c"
  shows "\<exists>c. studied_as_cause c \<and> (\<forall>other. above c other)"
  using assms by blast

lemma god_is_subject:
  assumes "\<And>t. studied t \<Longrightarrow> t = god \<or> related_to_god t"
    "under_aspect god god" "\<And>t. related_to_god t \<Longrightarrow> under_aspect t god"
    "\<And>a. (\<forall>t. studied t \<longrightarrow> under_aspect t a) \<Longrightarrow> subject a"
  shows "subject god"
  using assms by metis

lemma argument_from_articles:
  assumes "\<And>p. article p \<Longrightarrow> true_claim p" "\<And>p. demonstrated p \<Longrightarrow> true_claim p"
    "\<And>p. true_claim p \<Longrightarrow> \<not> true_claim (contrary p)"
    "\<And>p q. accepted p \<Longrightarrow> follows p q \<Longrightarrow> accepted q"
  shows "(\<forall>p q. article p \<longrightarrow> accepted p \<longrightarrow> follows p q \<longrightarrow> accepted q) \<and>
    (\<forall>p. article p \<longrightarrow> \<not> demonstrated (contrary p))"
  using assms by blast

lemma teaching_by_sensible_likeness:
  assumes "\<And>t. spiritual t \<Longrightarrow> \<exists>i. sensible i \<and> represents i t"
    "\<And>i t. sensible i \<Longrightarrow> represents i t \<Longrightarrow> apt i t"
  shows "\<forall>t. spiritual t \<longrightarrow> (\<exists>i. represents i t \<and> apt i t)"
  using assms by blast

definition spiritual_sense where
  "spiritual_sense literal_reading figures w t \<longleftrightarrow> (\<exists>r. literal_reading w r \<and> figures r t)"

lemma spiritual_sense_requires_literal:
  "spiritual_sense literal_reading figures w t \<Longrightarrow> \<exists>r. literal_reading w r"
  unfolding spiritual_sense_def by blast

end
