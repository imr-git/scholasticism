theory Moral_Divine_Causality
  imports Moral_Malice
begin

lemma an_omission_is_imputable_only_if_aid_was_due:
  fixes aidDue imputableOmission justWithholding :: "'a \<Rightarrow> bool"
    and caseAtHand :: "'a"
  assumes "justWithholding caseAtHand"
    "\<forall> x. justWithholding x \<longrightarrow> \<not> aidDue x"
    "\<forall> x. imputableOmission x \<longrightarrow> aidDue x"
  shows "\<not> imputableOmission caseAtHand"
  using assms by blast

lemma the_act_and_its_defect_answer_to_distinct_causes:
  fixes positiveCause deficientCause :: "'a \<Rightarrow> 'c \<Rightarrow> bool"
    and being defective :: "'a \<Rightarrow> bool"
    and divine creature :: "'c"
    and a :: "'a"
  assumes "being a"
    "defective a"
    "\<forall> x. being x \<longrightarrow> positiveCause x divine"
    "\<forall> x. defective x \<longrightarrow> deficientCause x creature"
  shows "positiveCause a divine \<and> deficientCause a creature"
  using assms by blast

lemma hardening_has_an_active_and_a_privative_aspect:
  fixes clingsToEvil aidWithheld :: "'a \<Rightarrow> bool"
    and causeOfAversion causeOfWithdrawal :: "'a \<Rightarrow> 'c \<Rightarrow> bool"
    and a :: "'a"
    and sinner god :: "'c"
  assumes "clingsToEvil a"
    "aidWithheld a"
    "\<forall> x. clingsToEvil x \<longrightarrow> causeOfAversion x sinner"
    "\<forall> x. aidWithheld x \<longrightarrow> causeOfWithdrawal x god"
  shows "causeOfAversion a sinner \<and> causeOfWithdrawal a god"
  using assms by blast

lemma a_temporal_privation_can_serve_a_medicinal_end:
  fixes blindness orderedToHealing medicinal :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "blindness a"
    "orderedToHealing a"
    "\<forall> x. orderedToHealing x \<longrightarrow> medicinal x"
  shows "\<exists> x. blindness x \<and> medicinal x"
  using assms by blast

end
