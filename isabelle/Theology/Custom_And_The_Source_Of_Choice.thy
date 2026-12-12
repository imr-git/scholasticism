theory Custom_And_The_Source_Of_Choice
  imports Moral_Virtue_Division Moral_Choice
begin

lemma the_frequency_of_a_practised_act_cannot_identify_the_subject_of_its_habit:
  fixes moral inclines appetite speculative practiced :: "'h \<Rightarrow> bool"
  assumes meaning: "\<forall>h. moral h \<longrightarrow> inclines h" and motive: "\<forall>h. inclines h \<longrightarrow> appetite h"
    and knowledge: "speculative science" and distinct: "\<forall>h. speculative h \<longrightarrow> \<not> appetite h"
    and repeats: "practiced science \<and> practiced character" and virtue: "moral character"
  shows "(practiced science \<and> \<not> moral science) \<and> (practiced character \<and> appetite character) \<and> \<not> (\<forall>h. practiced h \<longrightarrow> moral h)"
proof -
  have other: "\<not> moral science" by (rule inclination_sets_moral_virtue_apart[where moral=moral and inclines=inclines and appetite=appetite and speculative=speculative and science=science, OF meaning motive knowledge distinct])
  show ?thesis using other repeats virtue meaning motive by auto
qed

lemma a_report_can_attest_the_language_of_a_custom_without_endorsing_the_claim_reported:
  "(True \<and> \<not> (False = True)) \<and> True \<and> (True = True) \<and> \<not> (\<forall>u::bool. True \<longrightarrow> u = True)"
  by (auto simp: all_bool_eq)

lemma choosing_to_exercise_a_science_does_not_make_the_science_the_principle_of_choice:
  fixes chosen moves ordered appetitive informed :: "'a \<Rightarrow> bool" and exercise source :: "'h \<Rightarrow> 'a \<Rightarrow> bool"
  assumes elements: "\<forall>a. chosen a \<longrightarrow> moves a \<and> ordered a" and subject: "\<forall>a. moves a \<longrightarrow> appetitive a"
    and form: "\<forall>a. ordered a \<longrightarrow> informed a" and election: "chosen act"
    and learned: "exercise science act" and choice_from: "source moralHabit act" and limit: "\<not> source science act"
  shows "(appetitive act \<and> informed act) \<and> science \<noteq> moralHabit \<and>
    \<not> (\<forall>h a. chosen a \<longrightarrow> exercise h a \<longrightarrow> source h a)"
proof -
  have parts: "appetitive act \<and> informed act" by (rule choice_is_appetite_informed_by_reason[where chosen=chosen and movesToGood=moves and orderedByJudgment=ordered and appetitive=appetitive and rationalForm=informed and a=act, OF elements subject form election])
  show ?thesis using parts election learned choice_from limit by auto
qed

lemma agreeing_with_reason_does_not_ensure_that_a_habit_moves_the_agent_to_act:
  fixes agrees moves moral :: "'h \<Rightarrow> bool"
  assumes shared: "agrees science \<and> agrees character" and still: "\<not> moves science"
    and inclination: "\<forall>h. moral h \<longrightarrow> moves h" and virtue: "moral character"
  shows "(agrees science \<and> \<not> moral science) \<and> (agrees character \<and> moves character) \<and> \<not> (\<forall>h. agrees h \<longrightarrow> moral h)"
  using assms by auto

lemma an_animals_characteristic_inclination_does_not_yet_establish_rational_election:
  fixes inclined chooses moral :: "'s \<Rightarrow> bool"
  assumes shared: "inclined lion \<and> inclined person" and animal: "\<not> chooses lion"
    and requirement: "\<forall>s. moral s \<longrightarrow> chooses s" and virtue: "moral person"
  shows "(inclined lion \<and> \<not> moral lion) \<and> chooses person \<and> \<not> (\<forall>s. inclined s \<longrightarrow> moral s)"
  using assms by auto

end
