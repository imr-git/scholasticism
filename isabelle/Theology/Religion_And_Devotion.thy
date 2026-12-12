theory Religion_And_Devotion
  imports Religion_As_Virtue
begin

lemma readiness_to_serve_is_an_act_of_will_before_external_performance:
  fixes readyForService actOfWill alreadyExecuted :: "'a \<Rightarrow> bool"
    and offering :: "'a"
  assumes "readyForService offering"
    "\<forall> a. readyForService a \<longrightarrow> actOfWill a"
    "\<not> alreadyExecuted offering"
  shows "actOfWill offering \<and> \<not> alreadyExecuted offering"
  using assms by blast

lemma readiness_and_execution_can_belong_to_the_same_virtue_through_their_object:
  fixes objectOf :: "'a \<Rightarrow> 'g"
    and habitKind :: "'a \<Rightarrow> 'v"
    and readiness performance :: "'a"
  assumes "objectOf readiness = objectOf performance"
    "\<forall> a b. objectOf a = objectOf b \<longrightarrow> habitKind a = habitKind b"
  shows "habitKind readiness = habitKind performance"
  using assms by blast

lemma contemplation_of_ones_need_can_remove_an_impediment_to_devotion:
  fixes seesNeed reliesOnGod presumesSelfSufficiency :: "'p \<Rightarrow> bool"
    and worshipper :: "'p"
  assumes "seesNeed worshipper"
    "\<forall> p. seesNeed p \<longrightarrow> reliesOnGod p"
    "\<forall> p. reliesOnGod p \<longrightarrow> \<not> presumesSelfSufficiency p"
  shows "\<not> presumesSelfSufficiency worshipper"
  using assms by blast

lemma joy_in_divine_help_can_coexist_with_sorrow_over_ones_defects:
  fixes hopesInDivineAid seesDefect rejoices grieves :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "hopesInDivineAid person"
    "seesDefect person"
    "\<forall> p. hopesInDivineAid p \<longrightarrow> rejoices p"
    "\<forall> p. seesDefect p \<longrightarrow> grieves p"
  shows "rejoices person \<and> grieves person"
  using assms by blast

end
