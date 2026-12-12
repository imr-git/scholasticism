theory Ordering_A_Life
  imports Signs_And_Witness
begin

lemma a_dominant_end_can_name_a_life_amid_other_activities:
  fixes chieflyPursues sometimesPursues :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
    and receivesNameFrom :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
    and person :: "'p"
    and contemplation action :: "'a"
  assumes "chieflyPursues person contemplation"
    "sometimesPursues person action"
    "\<forall> p a. chieflyPursues p a \<longrightarrow> receivesNameFrom p a"
  shows "receivesNameFrom person contemplation \<and> sometimesPursues person action"
  using assms by blast

lemma classifying_the_end_of_intellect_suffices_to_classify_its_principal_life:
  fixes endOfLife :: "'p \<Rightarrow> 'e"
    and truthAction outwardWork :: "'e \<Rightarrow> bool"
    and contemplative active :: "'p \<Rightarrow> bool"
  assumes "\<forall> e. truthAction e \<or> outwardWork e"
    "\<forall> p. truthAction (endOfLife p) \<longrightarrow> contemplative p"
    "\<forall> p. outwardWork (endOfLife p) \<longrightarrow> active p"
  shows "\<forall> p. contemplative p \<or> active p"
  using assms by blast

end
