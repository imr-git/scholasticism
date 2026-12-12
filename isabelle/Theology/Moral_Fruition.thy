theory Moral_Fruition
  imports Moral_Necessity
begin

lemma fruition_belongs_to_appetite:
  fixes fruition appetitive :: "'act \<Rightarrow> bool"
    and welcomes :: "'act \<Rightarrow> 'g \<Rightarrow> bool"
    and endGood :: "'g \<Rightarrow> bool"
    and a :: "'act"
  assumes "\<forall> x. fruition x \<longrightarrow> (\<exists> g. endGood g \<and> welcomes x g)"
    "\<forall> x g. endGood g \<longrightarrow> welcomes x g \<longrightarrow> appetitive x"
    "fruition a"
  shows "appetitive a"
  using assms by blast

lemma execution_alone_does_not_amount_to_fruition:
  fixes executes enjoys commands knows :: "'p \<Rightarrow> bool"
    and stone :: "'p"
  assumes "executes stone"
    "\<not> knows stone"
    "\<forall> x. enjoys x \<longrightarrow> commands x"
    "\<forall> x. commands x \<longrightarrow> knows x"
  shows "executes stone \<and> \<not> enjoys stone"
  using assms by blast

lemma bitter_medicine_is_no_fruit:
  fixes sweet quiets properlyEnjoyed :: "'g \<Rightarrow> bool"
    and bitterMedicine :: "'g"
  assumes "\<not> sweet bitterMedicine"
    "\<forall> g. properlyEnjoyed g \<longrightarrow> quiets g"
    "\<forall> g. quiets g \<longrightarrow> sweet g"
  shows "\<not> properlyEnjoyed bitterMedicine"
  using assms by blast

lemma intended_and_possessed_fruit:
  fixes heldAsLastInIntention possessed anticipatory complete :: "'g \<Rightarrow> bool"
    and g :: "'g"
  assumes "heldAsLastInIntention g"
    "\<not> possessed g"
    "\<forall> x. heldAsLastInIntention x \<longrightarrow> \<not> possessed x \<longrightarrow> anticipatory x"
    "\<forall> x. complete x \<longrightarrow> possessed x"
  shows "anticipatory g \<and> \<not> complete g"
  using assms by blast

end
