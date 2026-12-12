theory Moral_Capital_Vices
  imports Moral_Original_Subject
begin

lemma wealth_can_be_a_general_enabling_condition:
  fixes objectOf :: "'v \<Rightarrow> 'o"
    and accessible :: "'o \<Rightarrow> bool"
    and facilitated :: "'v \<Rightarrow> bool"
  assumes "\<forall> v. accessible (objectOf v)"
    "\<forall> v. accessible (objectOf v) \<longrightarrow> facilitated v"
  shows "\<forall> v. facilitated v"
  using assms by blast

lemma the_root_in_execution_differs_from_the_beginning_in_intention:
  fixes endSought suppliesMeans firstInIntention rootInExecution :: "'v \<Rightarrow> bool"
    and pride avarice :: "'v"
  assumes "endSought pride"
    "suppliesMeans avarice"
    "\<forall> x. endSought x \<longrightarrow> firstInIntention x"
    "\<forall> x. suppliesMeans x \<longrightarrow> rootInExecution x"
  shows "firstInIntention pride \<and> rootInExecution avarice"
  using assms by blast

lemma a_capital_vice_directs_other_faults_by_the_end:
  fixes forEndOf guidedBy :: "'a \<Rightarrow> 'v \<Rightarrow> bool"
    and capital :: "'v \<Rightarrow> bool"
    and v :: "'v"
    and a :: "'a"
  assumes "capital v"
    "forEndOf a v"
    "\<forall> x h. capital h \<longrightarrow> forEndOf x h \<longrightarrow> guidedBy x h"
  shows "guidedBy a v"
  using assms by blast

lemma sorrow_at_goods_can_take_three_different_directions:
  fixes ownDifficult neighborQuiet neighborVindictive sloth envy anger :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "ownDifficult a \<or> neighborQuiet a \<or> neighborVindictive a"
    "\<forall> x. ownDifficult x \<longrightarrow> sloth x"
    "\<forall> x. neighborQuiet x \<longrightarrow> envy x"
    "\<forall> x. neighborVindictive x \<longrightarrow> anger x"
  shows "sloth a \<or> envy a \<or> anger a"
  using assms by blast

end
