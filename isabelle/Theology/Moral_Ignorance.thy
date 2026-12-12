theory Moral_Ignorance
  imports Moral_Sin_Causes
begin

lemma concomitant_ignorance_does_not_explain_the_choice:
  fixes stillActsIfKnows knowledgeWouldPrevent ignoranceCauses :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "stillActsIfKnows a"
    "\<forall> x. stillActsIfKnows x \<longrightarrow> \<not> knowledgeWouldPrevent x"
    "\<forall> x. ignoranceCauses x \<longrightarrow> knowledgeWouldPrevent x"
  shows "\<not> ignoranceCauses a"
  using assms by blast

lemma invincible_ignorance_is_not_negligence:
  fixes invincible canLearn duty negligent :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "invincible a"
    "\<forall> x. invincible x \<longrightarrow> \<not> canLearn x"
    "\<forall> x. negligent x \<longrightarrow> duty x \<and> canLearn x"
  shows "\<not> negligent a"
  using assms by blast

lemma involuntary_causal_ignorance_can_excuse_entirely:
  fixes causalInvoluntaryIgnorance whollyInvoluntary voluntary culpable :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "causalInvoluntaryIgnorance a"
    "\<forall> x. causalInvoluntaryIgnorance x \<longrightarrow> whollyInvoluntary x"
    "\<forall> x. whollyInvoluntary x \<longrightarrow> \<not> voluntary x"
    "\<forall> x. culpable x \<longrightarrow> voluntary x"
  shows "\<not> culpable a"
proof -
  have lost: "whollyInvoluntary a" using assms by blast
  show ?thesis by (rule complete_involuntariness_excludes_sin[OF lost assms(3) assms(4)])
qed

lemma sought_ignorance_does_not_mitigate_as_an_involuntary_defect:
  fixes choosesIgnorance diminishedWill mitigatedByIgnorance :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "choosesIgnorance a"
    "\<forall> x. choosesIgnorance x \<longrightarrow> \<not> diminishedWill x"
    "\<forall> x. mitigatedByIgnorance x \<longrightarrow> diminishedWill x"
  shows "\<not> mitigatedByIgnorance a"
  using assms by blast

end
