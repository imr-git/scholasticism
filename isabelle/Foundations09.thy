theory Foundations09
  imports Main
begin

text \<open>DM 9.1, paragraphs 5–7, 13–18, 20–24. A judgment is false when it asserts something that fails to
  obtain. An appearance can mislead before anyone assents to it, and attending to just one aspect of
  a thing can be accurate. Suárez treats talk of false appearances and deceptive things as
  derivative.\<close>
lemma falsity_in_judgment:
  fixes assertion appearance :: "'a"
    and asserts agrees isFalseJudgment :: "'a \<Rightarrow> bool"
  assumes premise_account: "(\<forall>x. isFalseJudgment x \<longleftrightarrow> asserts x \<and> \<not> agrees x)"
      and premise_discordantAssertion: "asserts assertion \<and> \<not> agrees assertion"
      and premise_mereAppearance: "\<not> asserts appearance"
  shows "isFalseJudgment assertion \<and> \<not> isFalseJudgment appearance"
  using assms by blast

text \<open>DM 9.2, paragraphs 4–10. Under ordinary conditions, evidence that necessitates assent guarantees
  truth. On Suárez’s further premise, assent where the evidence falls short involves an exercise of
  will. A false judgment then depends on the will for the act of assent even if perception or
  testimony explains its content. The restriction to ordinary conditions matters to his reply about
  miracles.\<close>
lemma origin_of_error:
  fixes judges necessitatedByEvidence trueJudgment willMoves :: "'a \<Rightarrow> bool"
  assumes premise_evidence: "(\<forall>a. necessitatedByEvidence a \<longrightarrow> trueJudgment a)"
      and premise_exercise: "(\<forall>a. judges a \<longrightarrow> necessitatedByEvidence a \<or> willMoves a)"
  shows "(\<forall>a. judges a \<longrightarrow> \<not> trueJudgment a \<longrightarrow> willMoves a)"
  using assms by blast

text \<open>DM 9.3, paragraphs 7–8, 11–13. An object can be difficult for us to understand because its
  perfection exceeds our capacities, or because it offers too little for our way of understanding to
  grasp. Either mismatch can explain difficulty. In the first case the difficulty reflects a limit
  in the knower.\<close>
lemma disproportion_in_knowing:
  fixes higher lower :: "'a"
    and exceedsCapacity tooIndeterminate disproportion hardForUs :: "'a \<Rightarrow> bool"
  assumes premise_casesInQuestion: "exceedsCapacity higher \<and> tooIndeterminate lower"
      and premise_excess: "(\<forall>x. exceedsCapacity x \<longrightarrow> disproportion x)"
      and premise_defect: "(\<forall>x. tooIndeterminate x \<longrightarrow> disproportion x)"
      and premise_difficulty: "(\<forall>x. disproportion x \<longrightarrow> hardForUs x)"
  shows "hardForUs higher \<and> hardForUs lower"
  using assms by blast

end
