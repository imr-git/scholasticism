theory Moral_Vice
  imports Moral_Fruits
begin

lemma vice_opposes_the_constitution_of_virtue:
  fixes virtue dueDisposition vice :: "'h \<Rightarrow> bool"
    and h :: "'h"
  assumes "vice h"
    "\<forall> x. vice x \<longrightarrow> \<not> dueDisposition x"
    "\<forall> x. virtue x \<longrightarrow> dueDisposition x"
  shows "\<not> virtue h"
  using assms by blast

lemma vice_is_contrary_to_specifically_human_nature:
  fixes againstReason accordingToHumanNature vice :: "'h \<Rightarrow> bool"
    and h :: "'h"
  assumes "vice h"
    "\<forall> x. vice x \<longrightarrow> againstReason x"
    "\<forall> x. accordingToHumanNature x \<longrightarrow> \<not> againstReason x"
  shows "\<not> accordingToHumanNature h"
  using assms by blast

lemma the_act_gives_the_habit_its_moral_character:
  fixes inclines denominator priorInBadness :: "'d \<Rightarrow> 'd \<Rightarrow> bool"
    and vice evilAct :: "'d"
  assumes "inclines vice evilAct"
    "\<forall> h a. inclines h a \<longrightarrow> denominator a h"
    "\<forall> a h. denominator a h \<longrightarrow> priorInBadness a h"
  shows "priorInBadness evilAct vice"
  using assms by blast

lemma mortal_sin_excludes_virtue_depending_on_charity:
  fixes mortal charity infusedMoral :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "mortal a"
    "\<forall> x. mortal x \<longrightarrow> \<not> charity x"
    "\<forall> x. infusedMoral x \<longrightarrow> charity x"
  shows "\<not> infusedMoral a"
  using assms by blast

definition due_omission :: "bool \<Rightarrow> bool \<Rightarrow> 'a option \<Rightarrow> bool" where
  "due_omission owed voluntary performed \<longleftrightarrow> owed \<and> voluntary \<and> performed = None"

lemma omission_without_a_positive_constituent:
  assumes "owed" "voluntary"
  shows "due_omission owed voluntary (None :: 'a option) \<and> \<not>(\<exists>a :: 'a. Some a = None)"
  using assms by (simp add: due_omission_def)

lemma formal_and_material_conditions_of_sin:
  fixes human contraryToLaw disordered sin :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "human a"
    "contraryToLaw a"
    "\<forall> x. contraryToLaw x \<longrightarrow> disordered x"
    "\<forall> x. human x \<longrightarrow> disordered x \<longrightarrow> sin x"
  shows "sin a"
  using assms by blast

end
