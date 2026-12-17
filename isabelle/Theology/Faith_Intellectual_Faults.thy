theory Faith_Intellectual_Faults
  imports Faith_Impenitence
begin

lemma failure_to_exercise_intellect_does_not_imply_loss_of_reason:
  fixes rational currentlySees impeded :: "'a \<Rightarrow> bool"
    and person :: "'a"
  assumes "rational person"
    "impeded person"
    "\<forall> x. impeded x \<longrightarrow> \<not> currentlySees x"
  shows "\<not> (\<forall> x. \<not> currentlySees x \<longrightarrow> \<not> rational x)"
  using assms by blast

lemma a_difficult_apprehension_differs_from_total_blindness:
  fixes difficult apprehends blindTo :: "'a \<Rightarrow> 't \<Rightarrow> bool"
    and person :: "'a"
    and object :: "'t"
  assumes "difficult person object"
    "apprehends person object"
    "\<forall> a t. blindTo a t \<longrightarrow> \<not> apprehends a t"
  shows "difficult person object \<and> \<not> blindTo person object"
  using assms by blast

lemma preoccupation_can_impede_intellectual_abstraction:
  fixes absorbed freeToAbstract studiesIntelligible :: "'a \<Rightarrow> bool"
    and episode :: "'a"
  assumes "absorbed episode"
    "\<forall> a. absorbed a \<longrightarrow> \<not> freeToAbstract a"
    "\<forall> a. studiesIntelligible a \<longrightarrow> freeToAbstract a"
  shows "\<not> studiesIntelligible episode"
  using assms by blast

end
