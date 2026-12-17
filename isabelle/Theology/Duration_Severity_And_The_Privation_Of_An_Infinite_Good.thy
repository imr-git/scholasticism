theory Duration_Severity_And_The_Privation_Of_An_Infinite_Good
  imports Duration_Of_The_Act_And_The_Principle_Of_Repair
begin

lemma jeremiahs_petition_yields_the_annihilation_objection_only_under_a_literal_reading_of_reduction_to_nothing:
  fixes feared :: "'e"
    and calledNothing annihilates infinite :: "'e \<Rightarrow> bool"
  assumes "calledNothing feared"
    "\<forall> e. calledNothing e \<longrightarrow> annihilates e"
    "\<forall> e. annihilates e \<longrightarrow> infinite e"
  shows "infinite feared"
  using assms by blast

lemma pauls_claim_to_be_nothing_without_charity_is_compatible_with_a_subject_who_still_exists_and_can_receive_judgment:
  fixes speaker :: "'p"
    and existsNow charity nothingSpiritually annihilated :: "'p \<Rightarrow> bool"
  assumes "existsNow speaker"
    "\<not> charity speaker"
    "\<forall> p. \<not> charity p \<longrightarrow> nothingSpiritually p"
    "\<forall> p. annihilated p \<longrightarrow> \<not> existsNow p"
  shows "(nothingSpiritually speaker \<and> \<not> annihilated speaker) \<and> \<not> (\<forall> p. nothingSpiritually p \<longrightarrow> annihilated p)"
  using assms by blast

lemma using_the_rank_of_the_one_offended_to_measure_the_whole_penalty_needs_a_rule_transferring_it_to_every_aspect:
  fixes fault :: "'a"
    and againstInfinite gradedInfinite unboundedPain :: "'a \<Rightarrow> bool"
  assumes "againstInfinite fault"
    "\<forall> a. againstInfinite a \<longrightarrow> gradedInfinite a"
    "\<forall> a. gradedInfinite a \<longrightarrow> unboundedPain a"
  shows "unboundedPain fault"
  using assms by blast

lemma the_dignity_of_the_good_from_which_one_turns_determines_the_loss_without_measuring_the_created_movement_by_the_same_standard:
  fixes fault :: "'a"
    and infiniteObject finiteChoice unboundedChoice :: "'a \<Rightarrow> bool"
  assumes "infiniteObject fault"
    "finiteChoice fault"
    "\<forall> a. finiteChoice a \<longrightarrow> \<not> unboundedChoice a"
  shows "(infiniteObject fault \<and> \<not> unboundedChoice fault) \<and> \<not> (\<forall> a. infiniteObject a \<longrightarrow> unboundedChoice a)"
  using assms by blast

lemma a_burden_of_constant_size_one_can_be_present_at_every_numbered_instant_without_increasing_in_size:
  fixes t :: nat
  shows "(\<forall>n::nat. (\<lambda>_::nat. 1::nat) n = 1) \<and> (\<exists>later::nat. t < later \<and> (\<lambda>_::nat. 1::nat) later = 1)"
  by (auto intro!: exI[of _ "Suc t"])

lemma an_act_can_cease_while_the_stain_and_its_corresponding_liability_persist_at_the_later_time:
  fixes departure rest :: "'t"
    and moved separated stain liable :: "'t \<Rightarrow> bool"
  assumes "moved departure"
    "\<forall> t. moved t \<longrightarrow> separated rest"
    "\<not> moved rest"
    "\<forall> t. separated t \<longrightarrow> stain t"
    "\<forall> t. stain t \<longrightarrow> liable t"
  shows "(stain rest \<and> liable rest \<and> \<not> moved rest) \<and> \<not> (\<forall> t. liable t \<longrightarrow> moved t)"
proof -
 note s = a_journey_that_has_ended_can_have_produced_the_distance_that_still_explains_the_absence_of_light[where departure=departure and rest=rest and moved=moved and separated=separated and lack=stain, OF assms(1-4)]
 from s assms(5) show ?thesis by blast
qed

lemma giving_every_mortal_fault_an_identical_unbounded_degree_of_pain_conflicts_with_unequal_degrees_of_punishment:
  fixes first second :: "'a"
    and degree :: "'a \<Rightarrow> 'd"
    and maximum :: "'d"
    and grave :: "'a \<Rightarrow> bool"
  assumes "grave first \<and> grave second"
    "degree first \<noteq> degree second"
  shows "\<not> (\<forall> a. grave a \<longrightarrow> degree a = maximum)"
  using assms by metis

lemma a_loss_measured_by_the_good_forgone_and_a_positive_penalty_measured_by_the_finite_choice_can_coexist:
  fixes act :: "'a"
    and turnsFromGod seeksFinite losesInfinite finitePositive unboundedPositive :: "'a \<Rightarrow> bool"
  assumes "turnsFromGod act \<and> seeksFinite act"
    "\<forall> a. turnsFromGod a \<longrightarrow> losesInfinite a"
    "\<forall> a. seeksFinite a \<longrightarrow> finitePositive a"
    "\<forall> a. finitePositive a \<longrightarrow> \<not> unboundedPositive a"
  shows "(losesInfinite act \<and> finitePositive act) \<and> \<not> (\<forall> a. losesInfinite a \<longrightarrow> unboundedPositive a)"
proof -
 note h = loss_and_positive_penalty_follow_different_aspects[where turnsFromGod=turnsFromGod and seeksFinite=seeksFinite and losesInfinite=losesInfinite and finitePositivePenalty=finitePositive and a=act, OF assms(1-3)]
 from h assms(4) show ?thesis by blast
qed

end
