theory Speech_And_Instruction
  imports Speech_Across_Languages
begin

lemma speaking_a_common_language_does_not_exhaust_the_gift_of_teaching:
  fixes intelligible movesToAct fulfillsEveryAim :: "'s \<Rightarrow> bool"
    and speech :: "'s"
  assumes "intelligible speech"
    "\<not> movesToAct speech"
    "\<forall> s. fulfillsEveryAim s \<longrightarrow> movesToAct s"
  shows "\<exists> s. intelligible s \<and> \<not> fulfillsEveryAim s"
  using assms by blast

lemma a_restriction_on_public_office_does_not_entail_incapacity_for_private_instruction:
  fixes privateTeachingGift authorizedPublicly mayTeachAssembly :: "'p \<Rightarrow> bool"
    and womanTeacher :: "'p"
  assumes "privateTeachingGift womanTeacher"
    "\<not> authorizedPublicly womanTeacher"
    "\<forall> p. mayTeachAssembly p \<longrightarrow> authorizedPublicly p"
  shows "\<exists> p. privateTeachingGift p \<and> \<not> mayTeachAssembly p"
  using assms by blast

end
