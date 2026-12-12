theory Prudence_Precepts
  imports Prudence_And_Its_Counterfeits
begin

lemma general_commands_can_depend_on_prudence_in_their_application:
  fixes statedInDecalogue directsPrudence needsPrudence :: "'c \<Rightarrow> bool"
    and command :: "'c"
  assumes "statedInDecalogue command"
    "\<forall> c. statedInDecalogue c \<longrightarrow> needsPrudence c"
    "\<not> directsPrudence command"
  shows "needsPrudence command \<and> \<not> directsPrudence command"
  using assms by blast

lemma the_injustice_of_deception_can_be_prohibited_in_its_execution:
  fixes violatesDue prohibited :: "'a \<Rightarrow> bool"
    and executedFraud :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "executedFraud act"
    "\<forall> a. executedFraud a \<longrightarrow> violatesDue a"
    "\<forall> a. violatesDue a \<longrightarrow> prohibited a"
  shows "prohibited act"
  using assms by blast

end
