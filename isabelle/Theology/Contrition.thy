theory Contrition
  imports Main
begin

lemma the_past_can_be_repudiated:
  assumes "wills earlier deed" "\<not> wills now deed"
  shows "earlier \<noteq> now \<and> (\<exists>t. \<not> wills t deed)"
  using assms by blast

lemma divine_gift_and_free_choice_compatible:
  "\<exists>contributes :: bool \<Rightarrow> bool \<Rightarrow> bool.
    contributes False False \<and> contributes True False \<and> contributes False True \<and>
    (\<forall>agent. contributes agent True \<longrightarrow> agent = False)"
  apply (rule exI[of _ "\<lambda>agent aspect. aspect = False \<or> agent = False"])
  by simp

lemma remission_does_not_cancel_precept:
  assumes "\<And>d. enjoined d \<Longrightarrow> intended d" "enjoined confession" "enjoined satisfaction"
  shows "intended confession \<and> intended satisfaction"
  using assms by blast

lemma contrition_belongs_to_penance:
  assumes "\<And>a. contrite a \<Longrightarrow> repudiates_sin a"
    "\<And>a. repudiates_sin a \<Longrightarrow> upright a"
    "\<And>a. upright a \<Longrightarrow> repudiates_sin a \<Longrightarrow> act_of_penance a"
    "\<And>a. contrite a \<Longrightarrow> meritorious a"
    "\<And>a. meritorious a \<Longrightarrow> virtuous a"
  shows "\<forall>a. contrite a \<longrightarrow> act_of_penance a \<and> virtuous a"
  using assms by blast

lemma sorrow_in_two_powers:
  "\<exists>(sorrow :: bool \<Rightarrow> bool) passion virtuous.
    (\<forall>x. passion x \<longrightarrow> sorrow x \<and> \<not> virtuous x) \<and>
    sorrow True \<and> virtuous True \<and> passion False \<and> \<not> passion True"
  apply (rule exI[of _ "\<lambda>_. True"])
  apply (rule exI[of _ "\<lambda>x. x = False"])
  apply (rule exI[of _ "\<lambda>x. x = True"])
  by simp

lemma partial_and_complete_rejection:
  assumes "\<exists>p. \<not> rejected p"
  shows "\<not> (\<forall>p. rejected p)"
  using assms by blast

lemma an_elapsed_act_cannot_receive_charity:
  assumes "\<And>x t. receives x t \<Longrightarrow> at_time x t"
    "\<not> at_time earlier arrival" "receives later arrival"
  shows "\<not> receives earlier arrival \<and> earlier \<noteq> later"
  using assms by blast

lemma a_persistent_habit_and_successive_acts:
  "\<exists>(at_time :: bool option \<Rightarrow> bool \<Rightarrow> bool) formed.
    (at_time None False \<and> at_time None True \<and> \<not> formed None False \<and> formed None True) \<and>
    (at_time (Some False) False \<and> \<not> at_time (Some False) True) \<and>
    (\<not> at_time (Some True) False \<and> at_time (Some True) True \<and> formed (Some True) True)"
  apply (rule exI[of _ "\<lambda>x t. x = None \<or> x = Some t"])
  apply (rule exI[of _ "\<lambda>x t. (x = None \<or> x = Some t) \<and> t"])
  by simp

lemma different_principles_distinguish_acts:
  assumes "principle earlier = servile" "principle later = filial" "servile \<noteq> filial"
  shows "earlier \<noteq> later"
  using assms by auto

lemma no_unformed_habit_of_penance:
  assumes "\<And>h t. infused_will_habit h \<Longrightarrow> present h t \<Longrightarrow> charity t" "\<not> charity before_time"
  shows "\<not> (\<exists>h. infused_will_habit h \<and> present h before_time)"
  using assms by blast

lemma a_remaining_attachment_excludes_complete_repudiation:
  assumes "still_willed fault"
    "remission \<Longrightarrow> \<forall>f. repudiated f"
    "\<And>f. repudiated f \<Longrightarrow> \<not> still_willed f"
  shows "\<not> remission"
  using assms by blast

lemma uncertainty_blocks_the_proposed_excuse:
  assumes "remitted" "\<not> known_to_be_remitted" "excused_on_that_ground \<Longrightarrow> known_to_be_remitted"
  shows "remitted \<and> \<not> excused_on_that_ground"
  using assms by blast

end
