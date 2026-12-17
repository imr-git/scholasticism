theory Aquinas_TheNaturalRankOfTheRebelAndTheEvidenceForTwoOpinions
  imports Aquinas_TheSerpentsWalkAndTheSuccessionOfAngelicChoices Lombard_Angelic_Grace_And_Power_Arguments
begin

lemma being_called_a_cherub_excludes_supreme_rank_only_when_the_titular_description_fixes_membership_in_the_lower_order:
  fixes rebel seraph :: "'person"
    and namedCherub inCherub inSeraph :: "'person \<Rightarrow> bool"
    and rank :: "'person \<Rightarrow> nat"
  assumes "namedCherub rebel"
    "\<forall> p. namedCherub p \<longrightarrow> inCherub p"
    "inSeraph seraph"
    "\<forall> x y. inCherub x \<longrightarrow> inSeraph y \<longrightarrow> rank x < rank y"
  shows "rank rebel < rank seraph \<and> \<not> (\<forall> p. rank p \<le> rank rebel)"
  using assms by (meson not_le)

lemma a_failure_of_the_highest_creature_to_attain_beatitude_frustrates_the_divine_order_only_if_that_order_requires_each_highest_subject_to_attain_it:
  fixes highest :: "'person"
    and ordered falls attains :: "'person \<Rightarrow> bool"
    and frustrated :: "bool"
  assumes "ordered highest"
    "\<forall> p. falls p \<longrightarrow> \<not> attains p"
    "ordered highest \<longrightarrow> \<not> attains highest \<longrightarrow> frustrated"
    "\<not> frustrated"
  shows "\<not> falls highest"
  using assms by blast

lemma a_stronger_inclination_can_support_a_comparative_estimate_of_stability_while_stopping_short_of_making_fall_impossible:
  fixes lower higher :: "nat"
  assumes "0 < higher"
    "higher < lower"
  shows "higher \<noteq> 0 \<and> (0 < lower \<and> higher < lower)"
  using assms by auto

lemma gregorys_comparison_with_every_host_implies_strict_superiority_to_each_other_angel_under_the_interpretation_of_ezekiels_stones:
  fixes rebel :: "'person"
    and rank :: "'person \<Rightarrow> nat"
    and inHost :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and signifies :: "'stone \<Rightarrow> 'kind \<Rightarrow> bool"
    and beneath :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "\<forall> p. p \<noteq> rebel \<longrightarrow> (\<exists> h. inHost p h)"
    "\<forall> h. \<exists> s. signifies s h"
    "\<forall> s h. signifies s h \<longrightarrow> beneath h rebel"
    "\<forall> p h. p \<noteq> rebel \<longrightarrow> inHost p h \<longrightarrow> beneath h rebel \<longrightarrow> rank p < rank rebel"
  shows "(\<forall> p. p \<noteq> rebel \<longrightarrow> rank p < rank rebel) \<and> \<not> (\<exists> p. p \<noteq> rebel \<and> rank p = rank rebel)"
  proof -
    have h: "(\<forall>p. p \<noteq> rebel \<longrightarrow> rank p < rank rebel) \<and> (\<forall>p. rank p = rank rebel \<longrightarrow> p = rebel)" using the_stones_read_as_all_the_angelic_hosts_extend_the_strict_comparison_to_every_other_angel[where lucifer=rebel and rank=rank and inHost=inHost and signifies=signifies and beneath=beneath, OF assms] .
    show ?thesis using h by blast
  qed

lemma the_chief_of_the_terrestrial_order_can_rank_below_another_angel_while_some_of_his_own_order_remain_good:
  fixes chief faithful higher :: "'person"
    and earthly fallen :: "'person \<Rightarrow> bool"
    and rank :: "'person \<Rightarrow> nat"
  assumes "earthly chief \<and> earthly faithful"
    "fallen chief \<and> \<not> fallen faithful"
    "\<forall> x. earthly x \<longrightarrow> rank x \<le> rank chief"
    "rank chief < rank higher"
  shows "(earthly faithful \<and> rank faithful \<le> rank chief) \<and> \<not> (\<forall> p. rank p \<le> rank chief) \<and> chief \<noteq> faithful"
  using assms by (metis not_le)

lemma the_ranking_from_proneness_and_the_ranking_from_a_motive_for_pride_can_point_in_opposite_directions:
  fixes higher lower :: "'person"
    and outranks lessProne strongerOccasion :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and hasOccasion :: "'person \<Rightarrow> bool"
  assumes "outranks higher lower"
    "\<forall> x y. outranks x y \<longrightarrow> lessProne x y"
    "\<forall> x y. outranks x y \<longrightarrow> strongerOccasion x y"
    "hasOccasion lower"
    "\<forall> x y. strongerOccasion x y \<longrightarrow> hasOccasion y \<longrightarrow> hasOccasion x"
  shows "(lessProne higher lower \<and> strongerOccasion higher lower) \<and> (hasOccasion lower \<and> hasOccasion higher)"
  proof -
    have c: "lessProne higher lower \<and> strongerOccasion higher lower" using two_considerations_in_ranking_the_first_fallen_angel[where higher=higher and lower=lower and lessProne=lessProne and strongerMotive=strongerOccasion and higherRank=outranks, OF assms(1,2,3)] .
    show ?thesis using c assms(4,5) by blast
  qed

lemma knowledge_can_remain_in_the_rebel_while_the_charity_signified_by_seraph_cannot_coexist_with_mortal_sin:
  fixes rebel :: "'person"
    and knowledge sin charity cherubicDescription seraphicDescription :: "'person \<Rightarrow> bool"
  assumes "knowledge rebel \<and> sin rebel"
    "\<forall> p. knowledge p \<longrightarrow> cherubicDescription p"
    "\<forall> p. seraphicDescription p \<longrightarrow> charity p"
    "\<forall> p. charity p \<longrightarrow> \<not> sin p"
  shows "(cherubicDescription rebel \<and> \<not> seraphicDescription rebel) \<and> \<not> (\<forall> p. knowledge p \<longrightarrow> charity p)"
  using assms by blast

lemma the_creatures_failure_to_reach_its_due_end_can_still_fall_under_an_order_that_includes_just_judgment:
  fixes saved fallen :: "'person"
    and attains judged foreknown ordered :: "'person \<Rightarrow> bool"
  assumes "attains saved \<and> \<not> attains fallen"
    "judged fallen"
    "foreknown saved \<and> foreknown fallen"
    "\<forall> p. foreknown p \<longrightarrow> (attains p \<or> judged p) \<longrightarrow> ordered p"
  shows "(ordered saved \<and> ordered fallen) \<and> (\<not> attains fallen \<and> \<not> (\<forall> p. ordered p \<longrightarrow> attains p))"
  using assms by blast

lemma a_greater_inclination_to_good_in_the_highest_angel_is_compatible_with_an_available_choice_contrary_to_it:
  fixes highest lower :: "'person"
    and strength :: "'person \<Rightarrow> nat"
    and canRefuse necessitated :: "'person \<Rightarrow> bool"
  assumes "strength lower < strength highest"
    "canRefuse highest"
    "\<forall> p. necessitated p \<longrightarrow> \<not> canRefuse p"
  shows "(strength lower < strength highest \<and> \<not> necessitated highest) \<and> \<not> (\<forall> p q. strength q < strength p \<longrightarrow> necessitated p)"
  using assms by blast

end
