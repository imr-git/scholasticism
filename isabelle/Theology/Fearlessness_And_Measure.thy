theory Fearlessness_And_Measure
  imports Fear_And_Choice
begin

lemma absence_of_fear_can_reflect_a_defective_appreciation_of_a_good:
  fixes disregardsProperGood lacksDueFear virtuousFearlessness :: "'a \<Rightarrow> bool"
    and attitude :: "'a"
  assumes "disregardsProperGood attitude"
    "\<forall> a. disregardsProperGood a \<longrightarrow> lacksDueFear a"
    "\<forall> a. virtuousFearlessness a \<longrightarrow> \<not> lacksDueFear a"
  shows "\<not> virtuousFearlessness attitude"
  using assms by blast

lemma insufficient_fear_and_excessive_fear_both_fall_outside_fortitude:
  fixes tooLittle tooMuch appropriate courageous :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "tooLittle act \<or> tooMuch act"
    "\<forall> a. tooLittle a \<longrightarrow> \<not> appropriate a"
    "\<forall> a. tooMuch a \<longrightarrow> \<not> appropriate a"
    "\<forall> a. courageous a \<longrightarrow> appropriate a"
  shows "\<not> courageous act"
  using assms by blast

end
