theory The_Liability_Of_Concupiscence_And_The_Order_Of_The_Powers
  imports Desire_Hope_And_The_Return_To_Rest The_Plural_Of_The_Psalm_And_The_Singular_Of_John
begin

lemma an_act_of_a_natural_power_is_excluded_from_fault_if_every_such_act_is_assumed_to_preserve_the_order_of_nature:
  fixes desire :: "'a"
    and fromNaturalPower fitting sinful :: "'a \<Rightarrow> bool"
  assumes "fromNaturalPower desire"
    "\<forall> a. fromNaturalPower a \<longrightarrow> fitting a"
    "\<forall> a. sinful a \<longrightarrow> \<not> fitting a"
  shows "\<not> sinful desire"
  using assms by blast

lemma two_acts_of_the_same_natural_power_can_differ_in_whether_they_observe_the_measure_of_reason:
  fixes measured excess :: "'a"
    and fromAppetite withinReason fitting :: "'a \<Rightarrow> bool"
  assumes "fromAppetite measured \<and> fromAppetite excess"
    "withinReason measured \<and> \<not> withinReason excess"
    "\<forall> a. fromAppetite a \<longrightarrow> (fitting a \<longleftrightarrow> withinReason a)"
  shows "(fitting measured \<and> \<not> fitting excess) \<and> \<not> (\<forall> a. fromAppetite a \<longrightarrow> fitting a)"
  using assms by blast

lemma the_plural_passions_of_sins_in_romans_seven_do_not_single_out_one_passion_without_a_further_principle_of_priority:
  fixes desire other :: "'p"
    and implicated primary :: "'p \<Rightarrow> bool"
  assumes "desire \<noteq> other"
    "implicated desire \<and> implicated other"
    "primary desire \<and> \<not> primary other"
  shows "(\<exists> p q. implicated p \<and> implicated q \<and> p \<noteq> q) \<and> \<not> (\<forall> p q. implicated p \<longrightarrow> implicated q \<longrightarrow> (primary p \<longleftrightarrow> primary q))"
  using assms by metis

lemma the_scope_of_desire_encompasses_the_arduous_good_that_hope_pursues_while_also_including_an_easy_good:
  fixes prize easy :: "'o"
    and good arduous desired :: "'o \<Rightarrow> bool"
  assumes "good prize"
    "arduous prize"
    "good easy"
    "\<not> arduous easy"
    "\<forall> x. good x \<longrightarrow> desired x"
  shows "(\<exists> x. desired x \<and> arduous x) \<and> (\<exists> x. desired x \<and> \<not> arduous x) \<and> \<not> (\<forall> x. good x \<longrightarrow> arduous x)"
proof -
 note r = the_range_of_simple_good_includes_arduous_goods_and_can_exceed_their_range[where prize=prize and easy=easy and good=good and arduous=arduous, OF assms(1-4)]
 from r assms(3-5) show ?thesis by blast
qed

lemma primacy_of_intellect_would_make_ignorance_the_principal_name_only_if_the_rank_of_every_defect_followed_the_rank_of_its_power:
  fixes intellect appetite :: "'p"
    and ignorance desire :: "'d"
    and higher :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and defectOf :: "'d \<Rightarrow> 'p \<Rightarrow> bool"
    and namedBefore :: "'d \<Rightarrow> 'd \<Rightarrow> bool"
  assumes "higher intellect appetite"
    "defectOf ignorance intellect \<and> defectOf desire appetite"
    "\<forall> d e p q. defectOf d p \<longrightarrow> defectOf e q \<longrightarrow> higher p q \<longrightarrow> namedBefore d e"
  shows "namedBefore ignorance desire"
  using assms by blast

lemma the_lower_appetites_interference_with_a_particular_judgment_explains_how_ignorance_can_be_a_secondary_effect_in_one_route_to_fault:
  fixes agent :: "'a"
    and knows disturbed applies appearance choice obscured :: "'a \<Rightarrow> bool"
  assumes "knows agent"
    "disturbed agent"
    "\<forall> p. disturbed p \<longrightarrow> \<not> applies p"
    "appearance agent"
    "\<forall> p. appearance p \<longrightarrow> disturbed p \<longrightarrow> choice p"
    "\<forall> p. knows p \<longrightarrow> \<not> applies p \<longrightarrow> obscured p"
  shows "(disturbed agent \<and> obscured agent \<and> choice agent) \<and> \<not> (\<forall> p. knows p \<longrightarrow> applies p)"
proof -
 note r = habitual_knowledge_of_a_prohibition_can_survive_both_the_loss_of_its_particular_application_and_the_attraction_of_an_apparent_good[where agent=agent and knows=knows and disturbed=disturbed and applies=applies and appearance=appearance and choice=choice, OF assms(1-5)]
 from r assms(2,6) show ?thesis by blast
qed

lemma augustines_release_of_liability_while_weakness_remains_limits_the_identity_language_of_the_counterauthority:
  fixes deed inclination :: "'c"
    and active liable :: "'c \<Rightarrow> bool"
  assumes "\<not> active deed"
    "liable deed"
    "active inclination"
    "\<not> liable inclination"
  shows "(\<exists> x. active x \<and> \<not> liable x) \<and> (\<exists> y. liable y \<and> \<not> active y) \<and> \<not> (\<forall> x. active x \<longleftrightarrow> liable x)"
proof -
 note r = the_completed_offense_and_the_remaining_inclination_separate_continuance_of_an_act_from_continuance_of_its_liability[where deed=deed and inclination=inclination and active=active and liable=liable, OF assms]
 from r show ?thesis by blast
qed

lemma the_loss_of_the_ordering_of_the_will_to_god_explains_both_the_formal_defect_and_the_material_disorder_of_the_lower_powers:
  fixes person :: "'a"
    and lacksJustice disordered seeksChangeable formal material :: "'a \<Rightarrow> bool"
  assumes "lacksJustice person"
    "\<forall> p. lacksJustice p \<longrightarrow> disordered p"
    "\<forall> p. disordered p \<longrightarrow> seeksChangeable p"
    "\<forall> p. lacksJustice p \<longrightarrow> formal p"
    "\<forall> p. seeksChangeable p \<longrightarrow> material p"
  shows "(formal person \<and> material person) \<and> (disordered person \<and> seeksChangeable person)"
proof -
 note r = formal_privation_and_material_concupiscence_differ_in_role[where lacksJustice=lacksJustice and powersDisordered=disordered and seeksChangeable=seeksChangeable and formalDefect=formal and materialConcupiscence=material and a=person, OF assms]
 from r assms(1-3) show ?thesis by blast
qed

end
