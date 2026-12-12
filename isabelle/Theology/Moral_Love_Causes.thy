theory Moral_Love_Causes
  imports Moral_Love
begin

lemma goodness_is_objective_cause_of_love:
  fixes loves pleasing goodFor objectMoves :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and p :: "'p"
    and g :: "'g"
  assumes "\<forall> x y. loves x y \<longrightarrow> pleasing x y"
    "\<forall> x y. pleasing x y \<longrightarrow> goodFor x y"
    "\<forall> x y. pleasing x y \<longrightarrow> objectMoves x y"
    "loves p g"
  shows "goodFor p g \<and> objectMoves p g"
  using assms by blast

lemma knowledge_required_for_elicited_love:
  fixes loves presented apprehended :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and p :: "'p"
    and g :: "'g"
  assumes "\<forall> x y. loves x y \<longrightarrow> presented x y"
    "\<forall> x y. presented x y \<longrightarrow> apprehended x y"
    "\<not> apprehended p g"
  shows "\<not> loves p g"
  using assms by blast

lemma common_form_disposes_to_benevolence:
  fixes has :: "'p \<Rightarrow> 'form \<Rightarrow> bool"
    and united disposedToGoodwill :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and p q :: "'p"
    and f :: "'form"
  assumes "has p f \<and> has q f"
    "\<forall> x y z. has x z \<longrightarrow> has y z \<longrightarrow> united x y"
    "\<forall> x y. united x y \<longrightarrow> disposedToGoodwill x y"
  shows "disposedToGoodwill p q"
  using assms by blast

lemma another_passion_cannot_originate_all_love:
  fixes love :: "'a \<Rightarrow> bool"
    and prior :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and passion :: "'a"
  assumes "\<exists> x. love x \<and> prior x passion"
    "\<forall> x y. prior x y \<longrightarrow> \<not> prior y x"
  shows "\<not> (\<forall> x. love x \<longrightarrow> prior passion x)"
  using assms by blast

end
