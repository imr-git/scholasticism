theory Moral_Necessity
  imports Moral_Movers
begin

lemma natural_inclination_to_truth_and_life:
  fixes fitsIntellect fitsSubstance fitsNature naturallyWilled :: "'g \<Rightarrow> bool"
    and truth life :: "'g"
  assumes "fitsIntellect truth"
    "fitsSubstance life"
    "\<forall> x. fitsIntellect x \<longrightarrow> fitsNature x"
    "\<forall> x. fitsSubstance x \<longrightarrow> fitsNature x"
    "\<forall> x. fitsNature x \<longrightarrow> naturallyWilled x"
  shows "naturallyWilled truth \<and> naturallyWilled life"
  using assms by blast

lemma an_object_does_not_necessitate_exercise:
  fixes considers wills :: "'state \<Rightarrow> 'g \<Rightarrow> bool"
    and g :: "'g"
  assumes "\<exists> s. \<not> considers s g"
    "\<forall> s x. wills s x \<longrightarrow> considers s x"
  shows "\<exists> s. \<not> wills s g"
  using assms by blast

lemma passion_does_not_necessitate_an_act_of_will:
  fixes bound free voluntary canResist :: "'state \<Rightarrow> bool"
    and s :: "'state"
  assumes "bound s \<or> free s"
    "\<forall> x. bound x \<longrightarrow> \<not> voluntary x"
    "\<forall> x. free x \<longrightarrow> canResist x"
    "voluntary s"
  shows "canResist s"
  using assms by blast

lemma providence_preserves_contingent_agency:
  fixes openCause :: "'cause \<Rightarrow> bool"
    and governs produces :: "'cause \<Rightarrow> 'act \<Rightarrow> bool"
    and contingent necessary :: "'act \<Rightarrow> bool"
    and will :: "'cause"
    and deed :: "'act"
  assumes "openCause will"
    "governs will deed"
    "produces will deed"
    "\<forall> c a. openCause c \<longrightarrow> governs c a \<longrightarrow> produces c a \<longrightarrow> contingent a"
    "\<forall> a. contingent a \<longrightarrow> \<not> necessary a"
  shows "contingent deed \<and> \<not> necessary deed"
  using assms by blast

end
