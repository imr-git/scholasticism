theory Moral_Fear
  imports Moral_Hope
begin

lemma fear_is_an_organic_appetitive_passion:
  fixes fear sensitive contracts affectsBody properPassion :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "\<forall> x. fear x \<longrightarrow> sensitive x \<and> contracts x"
    "\<forall> x. contracts x \<longrightarrow> affectsBody x"
    "\<forall> x. sensitive x \<longrightarrow> affectsBody x \<longrightarrow> properPassion x"
    "fear a"
  shows "properPassion a"
  using assms by blast

lemma fear_and_hope_distinguished_by_object:
  fixes object :: "'a \<Rightarrow> 'g"
    and apprehendedGood apprehendedEvil :: "'g \<Rightarrow> bool"
    and fear hope :: "'a"
  assumes "apprehendedEvil (object fear)"
    "apprehendedGood (object hope)"
    "\<forall> g. apprehendedGood g \<longrightarrow> \<not> apprehendedEvil g"
  shows "object fear \<noteq> object hope"
  using assms by metis

lemma natural_fear_still_requires_apprehension:
  fixes corruptive opposedToNature feared apprehended :: "'e \<Rightarrow> bool"
    and danger :: "'e"
  assumes "corruptive danger"
    "\<forall> x. corruptive x \<longrightarrow> opposedToNature x"
    "\<forall> x. feared x \<longrightarrow> apprehended x"
    "\<not> apprehended danger"
  shows "opposedToNature danger \<and> \<not> feared danger"
  using assms by blast

lemma shame_at_what_is_done_and_fear_of_disgrace:
  fixes prospectiveDisgrace performedDisgrace blush shame :: "'a \<Rightarrow> bool"
    and proposed past :: "'a"
  assumes "prospectiveDisgrace proposed"
    "performedDisgrace past"
    "\<forall> x. prospectiveDisgrace x \<longrightarrow> blush x"
    "\<forall> x. performedDisgrace x \<longrightarrow> shame x"
    "\<forall> x. performedDisgrace x \<longrightarrow> \<not> prospectiveDisgrace x"
  shows "blush proposed \<and> shame past \<and> proposed \<noteq> past"
  using assms by metis

end
