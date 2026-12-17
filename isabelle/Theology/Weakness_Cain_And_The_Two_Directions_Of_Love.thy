theory Weakness_Cain_And_The_Two_Directions_Of_Love
  imports Attention_Appearance_And_The_Practical_Rule_Under_Passion
begin

lemma the_force_of_a_passion_counts_against_weakness_only_if_strength_of_the_impulse_guarantees_strength_of_the_agents_governance:
  fixes episode :: "'a"
    and vehement weak :: "'a \<Rightarrow> bool"
  assumes "vehement episode"
    "\<forall> a. vehement a \<longrightarrow> \<not> weak a"
  shows "\<not> weak episode"
  using assms by blast

lemma a_stronger_movement_outside_the_due_order_can_make_the_operating_subject_weaker:
  fixes lesser greater :: "'a"
    and disturbance impairment :: "'a \<Rightarrow> nat"
  assumes "disturbance lesser < disturbance greater"
    "\<forall> x y. disturbance x < disturbance y \<longrightarrow> impairment x < impairment y"
  shows "(disturbance lesser < disturbance greater \<and> impairment lesser < impairment greater) \<and> \<not> (\<forall> x y. disturbance x < disturbance y \<longrightarrow> impairment y \<le> impairment x)"
  using assms by (metis not_le)

lemma remembering_that_humans_are_flesh_locates_weakness_in_bodily_frailty_only_if_that_frailty_exhausts_the_relevant_comparison:
  fixes flesh soul :: "'p"
    and fragile relevant :: "'p \<Rightarrow> bool"
  assumes "fragile flesh"
    "\<forall> x. relevant x \<longrightarrow> x = flesh"
    "soul \<noteq> flesh"
  shows "(fragile flesh \<and> \<not> relevant soul)"
  using assms by blast

lemma bodily_infirmity_can_leave_a_will_ready_while_a_passion_can_hinder_its_exercise:
  fixes sick passionate :: "'a"
    and physicallyWeak ready impaired :: "'a \<Rightarrow> bool"
  assumes "physicallyWeak sick \<and> ready sick"
    "impaired passionate"
    "\<forall> a. impaired a \<longrightarrow> \<not> ready a"
  shows "(physicallyWeak sick \<and> \<not> impaired sick) \<and> (impaired passionate \<and> \<not> ready passionate)"
  using assms by blast

lemma the_address_to_cain_excludes_weakness_only_if_what_a_person_can_rule_cannot_impede_the_rulers_exercise:
  fixes cain :: "'p"
    and canGovern impeded weak :: "'p \<Rightarrow> bool"
  assumes "canGovern cain"
    "\<forall> p. canGovern p \<longrightarrow> \<not> impeded p"
    "\<forall> p. weak p \<longrightarrow> impeded p"
  shows "\<not> weak cain"
  using assms by blast

lemma the_capacity_to_withhold_assent_can_coexist_with_a_real_impediment_to_its_exercise:
  fixes agent :: "'a"
    and canRefuse obstructed automaticallyAssents :: "'a \<Rightarrow> bool"
  assumes "canRefuse agent \<and> obstructed agent"
    "\<forall> a. canRefuse a \<longrightarrow> \<not> automaticallyAssents a"
  shows "(obstructed agent \<and> \<not> automaticallyAssents agent) \<and> \<not> (\<forall> a. canRefuse a \<longrightarrow> \<not> obstructed a)"
  using assms by blast

lemma a_disturbance_of_the_soul_can_prompt_the_comparison_with_illness_without_being_a_settled_disease_in_ciceros_technical_vocabulary:
  fixes passion :: "'a"
    and agitation disruptsReason illnessComparison settled :: "'a \<Rightarrow> bool"
  assumes "agitation passion \<and> \<not> settled passion"
    "\<forall> a. agitation a \<longrightarrow> disruptsReason a"
    "\<forall> a. disruptsReason a \<longrightarrow> illnessComparison a"
  shows "(illnessComparison passion \<and> \<not> settled passion) \<and> \<not> (\<forall> a. illnessComparison a \<longrightarrow> settled a)"
  using assms by blast

lemma a_passion_counts_as_weakness_when_the_disordered_power_impedes_the_operation_rational_governance_calls_for:
  fixes eye passion :: "'a"
    and resists obstructed weak normalVision :: "'a \<Rightarrow> bool"
  assumes "\<not> normalVision eye"
    "\<forall> a. \<not> normalVision a \<longrightarrow> obstructed a"
    "resists passion"
    "\<forall> a. resists a \<longrightarrow> obstructed a"
    "\<forall> a. obstructed a \<longrightarrow> weak a"
  shows "(obstructed eye \<and> weak eye) \<and> (obstructed passion \<and> weak passion)"
proof -
 note p = weakness_is_the_impairment_of_due_governance[where resistsRule=resists and obstructsDueAct=obstructed and weakness=weak and a=passion, OF assms(3-5)]
 show ?thesis
 proof (rule conjI)
   show "obstructed eye \<and> weak eye" using assms(1,2,5) by blast
   show "obstructed passion \<and> weak passion"
   proof (rule conjI)
     show "obstructed passion" using assms(3,4) by blast
     show "weak passion" by (rule p)
   qed
 qed
qed

lemma the_levitical_command_excludes_self_love_as_a_cause_only_if_the_self_love_used_as_measure_is_identical_in_order_with_every_instance:
  fixes measure :: "'l"
    and due causesFault :: "'l \<Rightarrow> bool"
  assumes "due measure"
    "\<forall> l. due l \<longrightarrow> \<not> causesFault l"
  shows "\<not> causesFault measure"
  using assms by blast

lemma the_love_of_ones_due_good_and_the_love_that_leads_to_contempt_for_god_differ_in_order_while_both_are_self_love:
  fixes fitting excessive :: "'l"
    and lovesSelf due contempt :: "'l \<Rightarrow> bool"
  assumes "(lovesSelf fitting \<and> due fitting) \<and> (lovesSelf excessive \<and> contempt excessive)"
    "\<forall> l. contempt l \<longrightarrow> \<not> due l"
  shows "((lovesSelf fitting \<and> due fitting) \<and> (lovesSelf excessive \<and> \<not> due excessive)) \<and> \<not> (\<forall> l. lovesSelf l \<longrightarrow> due l)"
  using assms by blast

lemma attributing_every_fault_to_concupiscence_excludes_love_as_a_cause_only_if_the_nearer_movement_exhausts_the_causal_order:
  fixes act :: "'a"
    and desire love :: "'p"
    and causes :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "causes desire act"
    "desire \<noteq> love"
    "\<forall> p q a. causes p a \<longrightarrow> causes q a \<longrightarrow> p = q"
  shows "\<not> causes love act"
  using assms by blast

lemma desire_for_a_good_can_be_moved_by_love_for_the_person_for_whom_the_good_is_wanted:
  fixes person :: "'p"
    and good :: "'g"
    and desiresFor :: "'p \<Rightarrow> 'g \<Rightarrow> 'p \<Rightarrow> bool"
    and loves :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and seeks :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
  assumes "desiresFor person good person"
    "\<forall> p g b. desiresFor p g b \<longrightarrow> loves p b"
    "\<forall> p g b. desiresFor p g b \<longrightarrow> seeks p g"
  shows "loves person person \<and> seeks person good"
  using assms by blast

lemma the_psalms_two_motives_require_a_further_premise_to_exclude_a_common_source_in_love_of_self:
  fixes frightened :: "'a"
    and fear proximateLove :: "'a \<Rightarrow> bool"
  assumes "fear frightened"
    "\<forall> a. fear a \<longrightarrow> \<not> proximateLove a"
  shows "\<not> (\<forall> a. proximateLove a)"
  using assms by blast

lemma both_pursuit_of_an_advantage_and_fear_of_losing_it_can_be_explained_by_love_for_the_intended_beneficiary:
  fixes seeks flees lovesSelf :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. seeks a \<or> flees a"
    "\<forall> a. seeks a \<longrightarrow> lovesSelf a"
    "\<forall> a. flees a \<longrightarrow> lovesSelf a"
  shows "\<forall> a. lovesSelf a"
  using assms by blast

lemma a_wrong_choice_for_a_friends_sake_excludes_self_love_only_if_a_motive_for_another_is_exclusive_of_every_self_regarding_motive:
  fixes deed :: "'a"
    and forFriend fromSelfLove :: "'a \<Rightarrow> bool"
  assumes "forFriend deed"
    "\<forall> a. forFriend a \<longrightarrow> \<not> fromSelfLove a"
  shows "\<not> (\<forall> a. fromSelfLove a)"
  using assms by blast

lemma a_friend_counted_as_another_self_can_be_the_beneficiary_of_a_choice_accounted_for_under_self_love:
  fixes agent friend :: "'p"
    and act :: "'a"
    and otherSelf :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and seeksFor motivatedAsForSelf :: "'a \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "otherSelf agent friend"
    "seeksFor act friend"
    "\<forall> a p q. otherSelf p q \<longrightarrow> seeksFor a q \<longrightarrow> motivatedAsForSelf a p"
  shows "seeksFor act friend \<and> motivatedAsForSelf act agent"
  using assms by blast

lemma augustines_two_cities_distinguish_self_love_reaching_contempt_for_god_from_an_unqualified_classification_of_every_self_regarding_affection:
  fixes act :: "'a"
    and sin earthly contemptuousLove :: "'a \<Rightarrow> bool"
  assumes "sin act"
    "\<forall> a. sin a \<longrightarrow> earthly a"
    "\<forall> a. earthly a \<longrightarrow> contemptuousLove a"
  shows "earthly act \<and> contemptuousLove act"
  using assms by blast

lemma the_reference_of_an_inordinate_temporal_pursuit_to_one_for_whom_the_good_is_wanted_explains_the_self_love_in_the_act:
  fixes act :: "'a"
    and sin pursues appropriates :: "'a \<Rightarrow> bool"
  assumes "sin act"
    "\<forall> a. sin a \<longrightarrow> pursues a"
    "\<forall> a. pursues a \<longrightarrow> appropriates a"
  shows "pursues act \<and> appropriates act"
proof -
 note r = inordinate_self_love_underlies_the_appropriation_of_apparent_good[where sins=sin and wantsTemporalWrongly=pursues and inordinateSelfLove=appropriates and a=act, OF assms]
 show ?thesis
 proof (rule conjI)
   show "pursues act" using assms(1,2) by blast
   show "appropriates act" by (rule r)
 qed
qed

end
