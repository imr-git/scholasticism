theory Hope_In_Its_Subjects
  imports Hope_And_Its_Object
begin

lemma divine_good_exceeds_the_scope_of_sense_appetite:
  fixes reaches :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and sensible :: "'g \<Rightarrow> bool"
    and senseAppetite :: "'p"
    and divineGood :: "'g"
  assumes "\<forall> g. reaches senseAppetite g \<longrightarrow> sensible g"
    "\<not> sensible divineGood"
  shows "\<not> reaches senseAppetite divineGood"
  using assms by blast

lemma present_possession_excludes_hope_under_the_same_description:
  assumes "possessed g" "\<And>x. possessed x \<Longrightarrow> \<not> prospect_future p x"
  shows "\<not> hope_object p g"
  using assms unfolding hope_object_def by blast

lemma an_apprehended_impossibility_excludes_the_act_of_hope:
  assumes "\<not> prospect_possible p g"
  shows "\<not> hope_object p g"
  using assms unfolding hope_object_def by blast

lemma hope_can_participate_in_the_certainty_of_its_guide:
  fixes guidedBy :: "'a \<Rightarrow> 'g \<Rightarrow> bool"
    and certainGuide :: "'g \<Rightarrow> bool"
    and certainTendency :: "'a \<Rightarrow> bool"
    and hoping :: "'a"
    and faith :: "'g"
  assumes "guidedBy hoping faith"
    "certainGuide faith"
    "\<forall> a g. guidedBy a g \<longrightarrow> certainGuide g \<longrightarrow> certainTendency a"
  shows "certainTendency hoping"
  using assms by blast

end
