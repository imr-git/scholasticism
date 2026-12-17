theory Ignorance_Mercy_And_The_Scope_Of_The_Roman_Gloss
  imports Which_Part_Of_The_Act_Remains_Voluntary
begin

lemma taking_ignorance_to_be_common_to_every_wrongdoer_excludes_mitigation_only_if_every_common_condition_is_incapable_of_mitigating:
  fixes ignorant wrong mitigated :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. wrong a \<longrightarrow> ignorant a"
    "(\<forall> a. wrong a \<longrightarrow> ignorant a) \<longrightarrow> (\<forall> a. wrong a \<longrightarrow> \<not> mitigated a)"
  shows "\<forall> a. wrong a \<longrightarrow> \<not> mitigated a"
  using assms by blast

lemma ignorance_following_a_passion_or_habit_does_not_by_its_presence_establish_an_ignorance_that_caused_the_sin:
  fixes episode :: "'a"
    and fromPassion followsIgnorance remotion causesByIgnorance :: "'a \<Rightarrow> bool"
  assumes "fromPassion episode"
    "\<forall> a. fromPassion a \<longrightarrow> followsIgnorance a"
    "\<not> remotion episode"
    "\<forall> a. causesByIgnorance a \<longrightarrow> remotion a"
  shows "(followsIgnorance episode \<and> \<not> causesByIgnorance episode) \<and> \<not> (\<forall> a. followsIgnorance a \<longrightarrow> causesByIgnorance a)"
  using assms by blast

lemma adding_a_culpable_ignorance_would_preclude_a_lighter_fault_if_the_gravity_of_the_subsequent_act_were_held_fixed:
  fixes before added :: "nat"
  assumes "0 < added"
  shows "before < before + added"
  using assms by simp

lemma when_the_first_fault_diminishes_the_gravity_of_the_second_by_more_than_its_own_gravity_the_pair_can_be_lighter_than_the_second_would_have_been:
  fixes first later reduction sober :: "nat"
  assumes "sober = later + reduction"
    "first < reduction"
  shows "first + later < sober \<and> \<not> sober \<le> first + later"
  using assms by arith

lemma the_gravest_grade_in_the_romans_gloss_concerns_ignorance_of_ones_contempt_and_refutes_a_claim_that_every_ignorance_mitigates:
  fixes impunity contempt unrecognized :: "'a"
    and grade :: "'a \<Rightarrow> nat"
    and ignorant mitigated :: "'a \<Rightarrow> bool"
  assumes "grade impunity < grade contempt \<and> grade contempt < grade unrecognized"
    "ignorant unrecognized"
    "\<forall> a. grade contempt < grade a \<longrightarrow> \<not> mitigated a"
  shows "(grade impunity < grade unrecognized \<and> \<not> mitigated unrecognized) \<and> \<not> (\<forall> a. ignorant a \<longrightarrow> mitigated a)"
  using assms by (meson less_trans)

lemma deliberate_ignorance_ingratitude_for_benefits_and_unbelief_offer_three_distinct_possible_scopes_for_the_severe_roman_judgment:
  fixes severe ordinary :: "'a"
    and affected ungrateful unbelieving ignorant mitigated :: "'a \<Rightarrow> bool"
  assumes "affected severe \<or> ungrateful severe \<or> unbelieving severe"
    "\<forall> a. affected a \<longrightarrow> ignorant a"
    "\<forall> a. ungrateful a \<longrightarrow> ignorant a"
    "\<forall> a. unbelieving a \<longrightarrow> ignorant a"
    "\<not> mitigated severe"
    "ignorant ordinary \<and> mitigated ordinary"
  shows "(ignorant severe \<and> \<not> mitigated severe) \<and> (ignorant ordinary \<and> mitigated ordinary) \<and> \<not> (\<forall> a. ignorant a \<longrightarrow> \<not> mitigated a)"
  using assms by blast

lemma a_double_penalty_for_the_drunk_person_would_exclude_mitigation_only_if_statutory_penalty_tracked_the_guilt_of_the_later_act_alone:
  fixes drunk sober :: "'a"
    and penalty blame :: "'a \<Rightarrow> nat"
    and mitigated :: "'a \<Rightarrow> bool"
  assumes "penalty sober < penalty drunk"
    "\<forall> x y. penalty x < penalty y \<longrightarrow> blame x < blame y"
    "mitigated drunk \<longrightarrow> blame drunk < blame sober"
  shows "\<not> mitigated drunk"
  using assms by (metis less_asym)

lemma a_legislators_heavier_penalty_can_respond_to_the_frequency_of_harm_even_where_the_agents_impaired_judgment_reduces_the_later_acts_imputability:
  fixes drunk sober :: "'a"
    and frequency penalty blame :: "'a \<Rightarrow> nat"
  assumes "frequency sober < frequency drunk"
    "\<forall> x y. frequency x < frequency y \<longrightarrow> penalty x < penalty y"
    "blame drunk < blame sober"
  shows "(penalty sober < penalty drunk \<and> blame drunk < blame sober) \<and> \<not> (\<forall> x y. penalty x < penalty y \<longrightarrow> blame x < blame y)"
  using assms by (metis less_asym)

lemma pauls_received_mercy_in_first_timothy_supplies_a_case_in_which_ignorance_counts_in_favor_of_the_offender:
  fixes paul :: "'a"
    and actedIgnorantly guilty ignoranceGroundForMercy alleviated :: "'a \<Rightarrow> bool"
  assumes "actedIgnorantly paul \<and> guilty paul \<and> ignoranceGroundForMercy paul"
    "\<forall> a. ignoranceGroundForMercy a \<longrightarrow> alleviated a"
  shows "(guilty paul \<and> alleviated paul) \<and> \<not> (\<forall> a. actedIgnorantly a \<longrightarrow> \<not> alleviated a)"
  using assms by blast

lemma indirectly_incurred_ignorance_can_reduce_willing_where_ignorance_sought_to_make_wrongdoing_easier_does_not:
  fixes affected indirect :: "'a"
    and seeksIgnorance diminished mitigated :: "'a \<Rightarrow> bool"
  assumes "seeksIgnorance affected"
    "\<forall> a. seeksIgnorance a \<longrightarrow> \<not> diminished a"
    "\<forall> a. mitigated a \<longrightarrow> diminished a"
    "diminished indirect"
    "\<forall> a. diminished a \<longrightarrow> \<not> seeksIgnorance a \<longrightarrow> mitigated a"
    "\<not> seeksIgnorance indirect"
  shows "(\<not> mitigated affected \<and> mitigated indirect) \<and> \<not> (\<forall> a. mitigated a \<longleftrightarrow> mitigated affected)"
proof -
 note n = sought_ignorance_does_not_mitigate_as_an_involuntary_defect[where choosesIgnorance=seeksIgnorance and diminishedWill=diminished and mitigatedByIgnorance=mitigated and a=affected, OF assms(1-3)]
 from n assms(4-6) show ?thesis by blast
qed

end
