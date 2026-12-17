theory Undue_Forms_Of_Worship
  imports Superstition_And_Measure
begin

lemma a_sign_presenting_a_fulfilled_mystery_as_future_misrepresents_its_time:
  fixes signifiesAsFuture :: "'r \<Rightarrow> 'e \<Rightarrow> bool"
    and alreadyFulfilled :: "'e \<Rightarrow> bool"
    and accuratelyRepresents :: "'r \<Rightarrow> 'e \<Rightarrow> bool"
    and rite :: "'r"
    and event :: "'e"
  assumes "signifiesAsFuture rite event"
    "alreadyFulfilled event"
    "\<forall> r e. signifiesAsFuture r e \<longrightarrow> accuratelyRepresents r e \<longrightarrow> \<not> alreadyFulfilled e"
  shows "\<not> accuratelyRepresents rite event"
  using assms by blast

lemma an_outward_observance_can_be_superfluous_relative_to_its_end:
  fixes achievesInteriorEnd proportionateToEnd excessiveInAmount :: "'a \<Rightarrow> bool"
    and practice :: "'a"
  assumes "\<not> achievesInteriorEnd practice"
    "\<forall> a. proportionateToEnd a \<longrightarrow> achievesInteriorEnd a"
    "\<not> excessiveInAmount practice"
  shows "\<not> proportionateToEnd practice \<and> \<not> excessiveInAmount practice"
  using assms by blast

end
