theory Moral_New_Law
  imports Moral_Judicial_Reasons
begin

lemma the_principal_element_of_the_new_law_is_inward:
  fixes confersLife preparesUse principal secondary :: "'e \<Rightarrow> bool"
    and grace teaching :: "'e"
  assumes "confersLife grace"
    "preparesUse teaching"
    "\<forall> x. confersLife x \<longrightarrow> principal x"
    "\<forall> x. preparesUse x \<longrightarrow> secondary x"
  shows "principal grace \<and> secondary teaching"
  using assms by blast

lemma the_letter_alone_does_not_confer_the_grace_that_justifies:
  fixes givesGrace justifies teachesPrecepts :: "'e \<Rightarrow> bool"
    and letter :: "'e"
  assumes "teachesPrecepts letter"
    "\<not> givesGrace letter"
    "\<forall> x. justifies x \<longrightarrow> givesGrace x"
  shows "teachesPrecepts letter \<and> \<not> justifies letter"
  using assms by blast

lemma the_earlier_law_prepares_recognition_of_the_need_for_grace:
  fixes experiencesWeakness recognizesNeed disposedToReceive :: "'a \<Rightarrow> bool"
    and people :: "'a"
  assumes "experiencesWeakness people"
    "\<forall> x. experiencesWeakness x \<longrightarrow> recognizesNeed x"
    "\<forall> x. recognizesNeed x \<longrightarrow> disposedToReceive x"
  shows "disposedToReceive people"
  using assms by blast

lemma variation_in_participation_does_not_imply_a_successor_law:
  fixes lawOf :: "'s \<Rightarrow> 'l"
    and degree :: "'s \<Rightarrow> 'd"
    and a b :: "'s"
  assumes "lawOf a = lawOf b"
    "degree a \<noteq> degree b"
  shows "\<not> (\<forall> x y. degree x \<noteq> degree y \<longrightarrow> lawOf x \<noteq> lawOf y)"
  using assms by blast

end
