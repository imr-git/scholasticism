theory Moral_Objects
  imports Moral_Circumstances
begin

lemma apparent_good_as_object:
  fixes wills appearsSuitable appearsGood :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and reallyGood :: "'g \<Rightarrow> bool"
    and p :: "'p"
    and g :: "'g"
  assumes "\<forall> x y. wills x y \<longrightarrow> appearsSuitable x y"
    "\<forall> x y. appearsSuitable x y \<longrightarrow> appearsGood x y"
    "wills p g"
    "\<not> reallyGood g"
  shows "appearsGood p g \<and> \<not> reallyGood g"
  using assms by blast

lemma faculty_reaches_means_and_ends:
  fixes intrinsicallyGood instrumentallyGood underAspectOfGood inRange :: "'g \<Rightarrow> bool"
    and endGood means :: "'g"
  assumes "intrinsicallyGood endGood"
    "instrumentallyGood means"
    "\<forall> x. intrinsicallyGood x \<longrightarrow> underAspectOfGood x"
    "\<forall> x. instrumentallyGood x \<longrightarrow> underAspectOfGood x"
    "\<forall> x. underAspectOfGood x \<longrightarrow> inRange x"
  shows "inRange endGood \<and> inRange means"
  using assms by blast

lemma willing_end_and_willing_means:
  fixes seeks asReason :: "'act \<Rightarrow> 'g \<Rightarrow> bool"
    and absolute later :: "'act"
    and health hireDoctor :: "'g"
  assumes "seeks absolute health"
    "\<not> seeks absolute hireDoctor"
    "seeks later hireDoctor"
    "\<forall> a. seeks a hireDoctor \<longrightarrow> asReason a health"
    "\<forall> a g. asReason a g \<longrightarrow> seeks a g"
  shows "seeks absolute health \<and> seeks later health \<and> seeks later hireDoctor \<and> absolute \<noteq> later"
  using assms by metis

end
