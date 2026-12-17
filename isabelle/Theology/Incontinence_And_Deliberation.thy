theory Incontinence_And_Deliberation
  imports Continence_And_Will
begin

lemma bodily_disposition_can_be_an_occasion_without_determining_choice:
  fixes strongPassion followsPassion incontinent :: "'a \<Rightarrow> bool"
    and resistance :: "'a"
  assumes "strongPassion resistance"
    "\<not> followsPassion resistance"
    "\<forall> a. incontinent a \<longrightarrow> followsPassion a"
  shows "\<not> (\<forall> a. strongPassion a \<longrightarrow> incontinent a)"
  using assms by blast

lemma a_figurative_use_of_unrestrained_desire_can_indicate_a_good_object:
  fixes intenseDesire fittingObject strictIncontinence :: "'a \<Rightarrow> bool"
    and loveOfGood :: "'a"
  assumes "intenseDesire loveOfGood"
    "fittingObject loveOfGood"
    "\<forall> a. strictIncontinence a \<longrightarrow> \<not> fittingObject a"
  shows "\<exists> a. intenseDesire a \<and> \<not> strictIncontinence a"
  using assms by blast

lemma a_settled_choice_can_mark_a_graver_disposition_than_a_passing_impulse:
  fixes moreSettledInWrong graverDisposition :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and habitual impulsive :: "'a"
  assumes "moreSettledInWrong habitual impulsive"
    "\<forall> a c. moreSettledInWrong a c \<longrightarrow> graverDisposition a c"
  shows "graverDisposition habitual impulsive"
  using assms by blast

lemma passion_and_resulting_harm_can_reverse_a_comparison_of_incontinence:
  fixes graverByPassion graverByHarm :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and lust anger :: "'a"
  assumes "graverByPassion lust anger"
    "graverByHarm anger lust"
    "\<forall> a c. graverByHarm a c \<longrightarrow> \<not> graverByHarm c a"
  shows "\<not> (\<forall> a c. graverByPassion a c \<longrightarrow> graverByHarm a c)"
  using assms by blast

end
