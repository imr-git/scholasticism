theory Aquinas_OneEndTwoKindsOfEffectAndTheNumerousParticulars
  imports Aquinas_OneDirectionForDifferentMovementsAndOpposedMeans
begin

lemma one_order_in_an_army_does_not_collapse_the_ordered_effects_into_a_single_effect:
  fixes preservation movement :: "'effect"
    and aim :: "'effect \<Rightarrow> 'goal"
  assumes "preservation \<noteq> movement"
    "aim preservation = aim movement"
  shows "(\<exists> x y. x \<noteq> y \<and> aim x = aim y) \<and> \<not> (\<forall> x y. aim x = aim y \<longrightarrow> x = y)"
  using assms by blast

lemma two_distinct_effects_can_be_traced_to_one_governor_if_the_governors_unity_is_counted_at_the_source:
  fixes keeps moves :: "'effect"
    and cause :: "'effect \<Rightarrow> 'agent"
  assumes "keeps \<noteq> moves"
    "cause keeps = cause moves"
  shows "(\<exists> x y. cause x = cause y \<and> x \<noteq> y) \<and> \<not> (\<forall> x y. cause x = cause y \<longrightarrow> x = y)"
  using assms by blast

lemma the_number_of_individual_instances_can_exceed_any_given_finite_bound_in_a_family_which_still_has_only_two_kinds:
  fixes n :: "nat"
  shows "2*n \<noteq> 2*n + 1 \<and> 2*n mod 2 = 0 \<and> (2*n+1) mod 2 = 1 \<and> n \<le> 2*n"
  by simp

lemma the_reading_that_deity_fills_its_effects_with_itself_has_a_different_recipient_from_the_reading_that_it_fills_itself:
  fixes god creature :: "'being"
    and fills :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
  assumes "god \<noteq> creature"
    "fills god creature"
  shows "(\<exists> x. fills god x \<and> x \<noteq> god) \<and> \<not> (\<forall> x. fills god x \<longrightarrow> x = god)"
  using assms by blast

lemma being_good_and_moving_another_to_good_give_two_distinct_respects_of_likeness_under_one_end:
  fixes agent neighbor :: "'being"
    and kept shares likeGood likeCause :: "'being \<Rightarrow> bool"
    and movesGood :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
  assumes "kept agent"
    "movesGood agent neighbor"
    "\<forall> p. kept p \<longrightarrow> likeGood p"
    "\<forall> p q. movesGood p q \<longrightarrow> shares p"
    "\<forall> p. shares p \<longrightarrow> likeCause p"
    "agent \<noteq> neighbor"
  shows "(likeGood agent \<and> likeCause agent) \<and> (\<exists> q. q \<noteq> agent \<and> movesGood agent q)"
  using conservation_and_communication_of_goodness_are_distinct_effects[where creature=agent and neighbor=neighbor and remainsGood=kept and communicates=shares and imitatesBeingGood=likeGood and imitatesCausingGood=likeCause and movesToGood=movesGood, OF assms(1,2,3,4,5)] assms(2,6) by metis

lemma two_general_means_and_a_single_end_can_be_distinguished_at_once_without_choosing_a_number_for_particular_governed_events:
  fixes preserved moved :: "'effect"
    and preservation movement :: "'kind"
    and kindOf :: "'effect \<Rightarrow> 'kind"
    and endOf :: "'kind \<Rightarrow> 'goal"
  assumes "kindOf preserved = preservation"
    "kindOf moved = movement"
    "preservation \<noteq> movement"
    "endOf preservation = endOf movement"
  shows "preserved \<noteq> moved \<and> kindOf preserved \<noteq> kindOf moved \<and> endOf (kindOf preserved) = endOf (kindOf moved)"
  using assms by auto

lemma ranking_in_goodness_and_movement_by_another_are_distinct_relations_inside_the_order_of_the_universe:
  fixes higher lower :: "'being"
    and rank :: "'being \<Rightarrow> nat"
    and moves :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
  assumes "rank lower < rank higher"
    "moves higher lower"
  shows "higher \<noteq> lower \<and> (\<exists> x y. rank y < rank x \<and> moves x y) \<and> \<not> (rank higher < rank lower)"
  using assms by auto

end
