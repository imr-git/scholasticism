theory Faith_Cause
  imports Faith_In_Its_Subjects
begin

lemma common_proclamation_is_insufficient_to_explain_different_assents:
  fixes hears :: "'a \<Rightarrow> 'c"
    and assents :: "'a \<Rightarrow> bool"
    and believer dissenter :: "'a"
  assumes "hears believer = hears dissenter"
    "assents believer \<and> \<not> assents dissenter"
  shows "\<not> (\<forall> x y. hears x = hears y \<longrightarrow> (assents x \<longleftrightarrow> assents y))"
  using assms by metis

lemma the_gift_of_faith_and_its_lack_of_form_have_different_explanations:
  fixes faithHabit causedByGod formedByCharity :: "'h \<Rightarrow> bool"
    and h :: "'h"
  assumes "faithHabit h"
    "\<forall> x. faithHabit x \<longrightarrow> causedByGod x"
    "\<not> formedByCharity h"
  shows "causedByGod h \<and> \<not> formedByCharity h"
  using assms by blast

end
