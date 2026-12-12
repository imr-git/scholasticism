theory Signs_And_Witness
  imports Speech_And_Instruction
begin

lemma a_visible_effect_can_serve_the_confirmation_of_a_teachers_message:
  fixes visible supernatural :: "'e \<Rightarrow> bool"
    and confirms :: "'e \<Rightarrow> 'p \<Rightarrow> bool"
    and sign :: "'e"
    and message :: "'p"
  assumes "visible sign"
    "supernatural sign"
    "\<forall> e. visible e \<longrightarrow> supernatural e \<longrightarrow> confirms e message"
  shows "\<exists> e. visible e \<and> confirms e message"
  using assms by blast

lemma a_sign_confirming_a_doctrine_need_not_attest_the_sanctity_of_the_speaker:
  fixes confirmsTruth :: "'e \<Rightarrow> bool"
    and throughPerson attestsHoliness :: "'e \<Rightarrow> 'p \<Rightarrow> bool"
    and sign :: "'e"
    and speaker :: "'p"
  assumes "confirmsTruth sign"
    "throughPerson sign speaker"
    "\<not> attestsHoliness sign speaker"
  shows "\<not> (\<forall> e p. confirmsTruth e \<longrightarrow> throughPerson e p \<longrightarrow> attestsHoliness e p)"
  using assms by blast

end
