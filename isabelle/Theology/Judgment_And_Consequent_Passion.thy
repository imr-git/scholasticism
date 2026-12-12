theory Judgment_And_Consequent_Passion
  imports Moral_Measured_Passion Suffering_Compassion_And_Mercy_Disputed
begin

lemma the_counsel_against_clouded_judgment_leaves_room_for_just_mercy:
  fixes clouds permits virtuous compassionate preservesJustice aids :: "'a \<Rightarrow> bool"
  assumes "clouds partial" "\<forall>x. clouds x \<longrightarrow> \<not> permits x" "\<forall>x. virtuous x \<longrightarrow> permits x"
    "compassionate relief" "preservesJustice relief" "aids relief"
    "\<forall>x. compassionate x \<longrightarrow> preservesJustice x \<longrightarrow> aids x \<longrightarrow> virtuous x"
  shows "\<not> virtuous partial \<and> \<not> clouds relief \<and> \<not> (\<forall>x. compassionate x \<longrightarrow> \<not> virtuous x)"
proof -
  have excluded: "\<not> virtuous partial"
    by (rule sallusts_account_of_compassion_disrupting_deliberation_excludes_it_only_under_that_description[OF assms(1-3)])
  have v: "virtuous relief" using assms(4-7) by blast
  have clear: "\<not> clouds relief" using v assms(2,3) by blast
  from excluded clear v assms(4) show ?thesis by blast
qed

lemma the_good_of_ordering_human_affection_depends_on_which_powers_the_agent_has:
  fixes possesses ordered :: "'a \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "will \<noteq> appetite" "ordered human will" "ordered human appetite"
    "\<forall>b p. ordered b p \<longrightarrow> possesses b p" "\<not> possesses angel appetite"
  shows "(\<exists>x y. x \<noteq> y \<and> ordered human x \<and> ordered human y) \<and> \<not> ordered angel appetite"
proof (intro conjI)
  show "\<exists>x y. x \<noteq> y \<and> ordered human x \<and> ordered human y"
    by (rule regulated_affection_extends_rational_good[where governed=ordered and p=human and will=will and appetite=appetite, OF assms(1-3)])
  show "\<not> ordered angel appetite" using assms(4,5) by blast
qed

lemma an_overflow_can_signal_existing_intensity_while_a_chosen_assist_adds_to_execution:
  fixes willing cooperation :: nat
  assumes "1 < willing" "0 < cooperation"
  shows "\<exists>(measure :: bool \<Rightarrow> nat) (signal :: bool \<Rightarrow> bool).
    signal False \<and> (signal False \<longrightarrow> 1 < willing) \<and>
    measure False = willing \<and> measure False < measure True"
proof -
  have gain: "willing < willing + cooperation" using assms(2) by arith
  show ?thesis
    apply (rule exI[where x="\<lambda>chosen. if chosen then willing + cooperation else willing"])
    apply (rule exI[where x="\<lambda>chosen. chosen = False \<and> 1 < willing"])
    using assms(1) gain by (simp only: if_False if_True; blast)
qed

lemma antecedent_mitigation_does_not_extend_to_all_passion_directed_toward_evil:
  fixes antecedent deliberate chosen overflow :: nat
  assumes "antecedent < deliberate" "deliberate < chosen" "overflow = deliberate"
  shows "antecedent < chosen \<and> antecedent < overflow \<and> \<not> chosen \<le> deliberate"
  using assms by auto

lemma reversing_both_comparative_and_subject_preserves_the_objections_order:
  fixes withPassion withoutPassion :: nat
  assumes "withPassion < withoutPassion"
  shows "withoutPassion > withPassion \<and> withPassion < withoutPassion \<and> \<not> withoutPassion < withPassion"
  using assms by auto

end
