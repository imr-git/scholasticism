theory Aquinas_CountingTheSpiratingPersonsAndTheSinglePrinciple
  imports Aquinas_ThroughTheSonAndTheOrderOfAction
begin

lemma identifying_spiration_with_having_the_common_nature_would_make_the_spirit_spirate_himself:
  fixes father spirit :: "'person"
    and nature :: "'person \<Rightarrow> 'kind"
    and spirates :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "spirates father spirit"
    "nature father = nature spirit"
    "\<not> spirates spirit spirit"
  shows "\<not> (\<forall> p q. nature p = nature q \<longrightarrow> spirates p spirit \<longrightarrow> spirates q spirit)"
  using assms by blast

lemma counting_principles_only_by_the_number_of_properties_would_count_the_father_twice:
  fixes father :: "'person"
    and generation spiration :: "'kind"
    and bearer :: "'kind \<Rightarrow> 'person"
  assumes "bearer generation = father \<and> bearer spiration = father"
    "generation \<noteq> spiration"
  shows "bearer generation = bearer spiration \<and> \<not> (\<forall> a c. bearer a = bearer c \<longrightarrow> a = c)"
  using assms by metis

lemma a_rule_transferring_notional_sourcehood_across_every_equal_likeness_would_transfer_it_to_the_spirit:
  fixes son spirit :: "'person"
    and likeness :: "'person \<Rightarrow> 'kind"
    and joint :: "'person \<Rightarrow> bool"
  assumes "likeness son = likeness spirit"
    "\<forall> p q. likeness p = likeness q \<longrightarrow> joint p \<longrightarrow> joint q"
    "\<not> joint spirit"
  shows "\<not> joint son"
  using assms by blast

lemma a_determinate_single_bearer_cannot_itself_be_both_the_father_and_the_distinct_son:
  fixes father son :: "'person"
  assumes "father \<noteq> son"
  shows "\<not> (\<exists> p. p = father \<and> p = son)"
  using assms by metis

lemma conversion_to_a_single_person_would_make_the_reverse_predication_impossible:
  fixes father son :: "'person"
  assumes "father \<noteq> son"
  shows "\<not> (\<forall> p. (p = father \<or> p = son) \<longleftrightarrow> p = father) \<and> \<not> (\<forall> p. (p = father \<or> p = son) \<longleftrightarrow> p = son)"
  using assms by metis

lemma the_objection_from_same_principle_needs_a_single_sense_for_the_assertion_and_the_denial:
  fixes spiration :: "'kind"
    and one same :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. one x \<longrightarrow> same x"
    "\<not> same spiration"
  shows "\<not> one spiration"
  using assms by blast

lemma the_plural_agents_of_spiration_would_multiply_principles_if_every_agent_had_its_own_spirative_power:
  fixes father son :: "'person"
    and acts :: "'person \<Rightarrow> bool"
    and power :: "'person \<Rightarrow> 'kind"
  assumes "acts father \<and> acts son"
    "father \<noteq> son"
    "\<forall> x y. acts x \<longrightarrow> acts y \<longrightarrow> power x = power y \<longrightarrow> x = y"
  shows "power father \<noteq> power son"
  using assms by blast

lemma augustines_one_principle_for_the_spirit_allows_one_principle_with_two_personal_bearers:
  fixes father son spirit :: "'person"
    and ground :: "'person \<Rightarrow> 'person \<Rightarrow> 'kind"
  assumes "ground father spirit = ground son spirit"
    "father \<noteq> son"
  shows "(\<exists> p q. p \<noteq> q \<and> ground p spirit = ground q spirit) \<and> \<not> (\<forall> p q. ground p spirit = ground q spirit \<longrightarrow> p = q)"
  using assms by metis

lemma the_absence_of_opposition_as_principle_leaves_one_spirative_ground_while_paternity_remains_distinct:
  fixes father son :: "'person"
    and principle :: "'person \<Rightarrow> 'kind"
    and opposed :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and paternal :: "'person \<Rightarrow> bool"
  assumes "\<forall> p q. principle p \<noteq> principle q \<longrightarrow> opposed p q"
    "\<not> opposed father son"
    "paternal father \<and> \<not> paternal son"
  shows "principle father = principle son \<and> father \<noteq> son"
  using one_spirative_power_of_father_and_son[where father=father and son=son and principleOf=principle and opposedAsPrinciple=opposed, OF assms(1,2)] assms(3) by metis

lemma counting_the_modes_in_which_the_father_is_principle_would_count_generation_and_spiration_twice_without_a_second_father:
  fixes father son spirit :: "'person"
    and paternity filiation spiration :: "'kind"
    and bears :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and ground :: "'person \<Rightarrow> 'person \<Rightarrow> 'kind"
  assumes "\<not> bears son paternity \<and> \<not> bears father filiation"
    "bears father spiration \<and> bears son spiration"
    "ground father son = paternity"
    "ground father spirit = spiration \<and> ground son spirit = spiration"
  shows "(ground father son \<noteq> ground father spirit \<and> ground father spirit = ground son spirit) \<and> \<not> (\<forall> a c. ground father a = ground father c)"
  using generation_and_common_spiration_distinguish_two_relative_grounds_of_being_a_principle[where father=father and son=son and spirit=spirit and paternity=paternity and filiation=filiation and spiration=spiration and bears=bears and ground=ground, OF assms] by blast

lemma a_substantive_counting_its_signified_form_can_be_singular_for_two_personally_distinct_subjects:
  fixes father son :: "'person"
    and deity spiration :: "'kind"
    and nature property :: "'person \<Rightarrow> 'kind"
  assumes "nature father = deity \<and> nature son = deity"
    "property father = spiration \<and> property son = spiration"
    "father \<noteq> son"
  shows "(nature father = nature son \<and> property father = property son) \<and> \<not> (\<forall> p q. property p = property q \<longrightarrow> p = q)"
  using assms by metis

lemma the_unitive_love_of_two_acting_subjects_can_proceed_through_one_spirative_property:
  fixes father son :: "'person"
    and property :: "'person \<Rightarrow> 'kind"
    and active unites :: "'person \<Rightarrow> bool"
  assumes "active father \<and> active son"
    "unites father \<and> unites son"
    "property father = property son"
    "father \<noteq> son"
  shows "(\<exists> a c. a \<noteq> c \<and> active a \<and> active c \<and> property a = property c) \<and> (unites father \<and> unites son)"
  using assms by metis

lemma two_properties_in_the_father_do_not_by_themselves_supply_two_personal_subjects:
  fixes generation spiration :: "'kind"
    and father :: "'person"
    and bearer :: "'kind \<Rightarrow> 'person"
  assumes "generation \<noteq> spiration"
    "bearer generation = father \<and> bearer spiration = father"
  shows "(generation \<noteq> spiration \<and> bearer generation = bearer spiration) \<and> \<not> (bearer generation \<noteq> father \<or> bearer spiration \<noteq> father)"
  using assms by metis

lemma equal_likeness_in_nature_does_not_transfer_the_personal_relation_of_spiration:
  fixes father son spirit :: "'person"
    and nature :: "'person \<Rightarrow> 'kind"
    and principle :: "'person \<Rightarrow> bool"
  assumes "nature father = nature son \<and> nature father = nature spirit"
    "principle son \<and> \<not> principle spirit"
  shows "nature son = nature spirit \<and> \<not> (\<forall> p q. nature p = nature q \<longrightarrow> principle p \<longrightarrow> principle q)"
  using assms by metis

lemma all_the_joint_bearers_are_the_father_and_none_of_them_is_the_father_are_both_false:
  fixes father son :: "'person"
    and bears :: "'person \<Rightarrow> bool"
  assumes "bears father \<and> bears son"
    "son \<noteq> father"
  shows "\<not> (\<forall> p. bears p \<longrightarrow> p = father) \<and> \<not> (\<forall> p. bears p \<longrightarrow> p \<noteq> father)"
  using assms by blast

lemma the_reverse_predication_can_refer_to_exactly_the_father_and_son_jointly:
  fixes father son :: "'person"
    and bears :: "'person \<Rightarrow> bool"
  assumes "\<forall> p. bears p \<longleftrightarrow> p = father \<or> p = son"
    "father \<noteq> son"
  shows "((\<forall> p. bears p \<longrightarrow> p = father \<or> p = son) \<and> bears father \<and> bears son) \<and> \<not> (\<forall> p. bears p \<longrightarrow> p = father)"
  using assms by metis

lemma the_same_principle_can_be_predicated_when_identity_is_taken_of_the_shared_ground:
  fixes father son :: "'person"
    and ground :: "'person \<Rightarrow> 'kind"
  assumes "ground father = ground son"
    "father \<noteq> son"
  shows "(\<forall> p::'kind \<Rightarrow> bool. p (ground father) \<longleftrightarrow> p (ground son)) \<and> father \<noteq> son"
  using assms by simp

lemma two_spirating_subjects_can_realize_one_spiration_while_an_adjective_counts_its_bearers:
  fixes father son :: "'person"
    and acts :: "'person \<Rightarrow> bool"
    and actOf :: "'person \<Rightarrow> 'kind"
  assumes "acts father \<and> acts son"
    "actOf father = actOf son"
    "father \<noteq> son"
  shows "(\<exists> p q. acts p \<and> acts q \<and> p \<noteq> q) \<and> \<not> (\<forall> p q. acts p \<longrightarrow> acts q \<longrightarrow> p \<noteq> q \<longrightarrow> actOf p \<noteq> actOf q)"
  using assms by metis

end
