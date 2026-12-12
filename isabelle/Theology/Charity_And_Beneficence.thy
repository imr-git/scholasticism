theory Charity_And_Beneficence
  imports Charity_And_Mercy
begin

lemma doing_the_good_one_wills_carries_goodwill_into_effect:
  fixes wishes effects :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and canDo :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and friend :: "'p"
    and good :: "'g"
  assumes "wishes friend good"
    "canDo friend good"
    "\<forall> p g. wishes p g \<longrightarrow> canDo p g \<longrightarrow> effects p g"
  shows "wishes friend good \<and> effects friend good"
  using assms by blast

lemma general_beneficence_is_exercised_under_concrete_opportunities:
  fixes goodwill opportunity assisted :: "'p \<Rightarrow> bool"
    and distant :: "'p"
  assumes "\<forall> p. goodwill p"
    "\<not> opportunity distant"
    "\<forall> p. assisted p \<longrightarrow> opportunity p"
  shows "goodwill distant \<and> \<not> assisted distant"
  using assms by blast

lemma extreme_need_can_override_the_usual_priority_of_kinship:
  fixes closer helpedFirst :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and relative stranger :: "'p"
  assumes "closer relative stranger"
    "helpedFirst stranger relative"
    "\<forall> x y. helpedFirst x y \<longrightarrow> \<not> helpedFirst y x"
  shows "\<not> (\<forall> x y. closer x y \<longrightarrow> helpedFirst x y)"
  using assms by blast

lemma the_general_good_of_a_friend_is_one_formal_object_for_love_and_beneficence:
  fixes formalGood :: "'a \<Rightarrow> 'g"
    and habitKind :: "'a \<Rightarrow> 'k"
    and willing doing :: "'a"
  assumes "formalGood willing = formalGood doing"
    "\<forall> x y. formalGood x = formalGood y \<longrightarrow> habitKind x = habitKind y"
  shows "habitKind willing = habitKind doing"
  using assms by blast

end
