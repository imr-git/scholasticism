theory The_Common_Fortunes_Of_Human_Life_And_The_End_Of_Reward
  imports Lombard_Decalogue_And_Veracity_Arguments The_Interrupted_Movement_Growth_And_Perseverance
begin

lemma the_temporal_promises_in_deuteronomy_supply_a_case_of_temporal_goods_named_as_rewards:
  fixes blessing :: "'g"
    and temporal promisedForObedience calledReward :: "'g \<Rightarrow> bool"
  assumes "temporal blessing \<and> promisedForObedience blessing"
    "\<forall> g. promisedForObedience g \<longrightarrow> calledReward g"
  shows "\<exists> g. temporal g \<and> calledReward g"
  using assms by blast

lemma the_same_temporal_blessing_can_be_a_present_promise_and_a_figure_of_a_spiritual_good:
  fixes land spiritualGood :: "'g"
    and promised present :: "'g \<Rightarrow> bool"
    and figures :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
  assumes "promised land \<and> present land"
    "figures land spiritualGood"
    "\<not> present spiritualGood"
  shows "(promised land \<and> figures land spiritualGood) \<and> land \<noteq> spiritualGood"
  using assms by metis

lemma the_examples_of_the_midwives_and_the_babylonian_army_present_temporal_returns_without_by_themselves_identifying_the_morality_of_every_means:
  fixes rescue service :: "'a"
    and houses egypt :: "'g"
    and temporal :: "'g \<Rightarrow> bool"
    and returnedFor :: "'g \<Rightarrow> 'a \<Rightarrow> bool"
    and temporalReturn :: "'a \<Rightarrow> bool"
  assumes "temporal houses \<and> returnedFor houses rescue"
    "temporal egypt \<and> returnedFor egypt service"
    "\<forall> a g. temporal g \<longrightarrow> returnedFor g a \<longrightarrow> temporalReturn a"
  shows "temporalReturn rescue \<and> temporalReturn service"
  using assms by blast

lemma the_midwives_intention_to_save_the_children_and_the_kings_ambition_do_not_receive_the_same_moral_attribution_as_every_event_in_their_service:
  fixes rescue lie royalService :: "'a"
    and rewarded faulty servesGodsPurpose intendsToServeGod :: "'a \<Rightarrow> bool"
    and contributes :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "rewarded rescue"
    "contributes lie rescue"
    "faulty lie"
    "\<forall> a. faulty a \<longrightarrow> \<not> rewarded a"
    "servesGodsPurpose royalService \<and> \<not> intendsToServeGod royalService"
  shows "((rewarded rescue \<and> \<not> rewarded lie) \<and> \<not> (\<forall> x y. contributes x y \<longrightarrow> rewarded y \<longrightarrow> rewarded x)) \<and> \<not> (\<forall> a. servesGodsPurpose a \<longrightarrow> intendsToServeGod a)"
proof -
  note midwives = a_saving_effect_can_be_rewarded_without_making_the_falsehood_rewardable[where rescue=rescue and lie=lie and rewarded=rewarded and faulty=faulty and contributes=contributes, OF assms(1-4)]
  from midwives assms(5) show ?thesis by blast
qed

lemma the_punishment_at_sodom_would_imply_a_temporal_reward_under_a_symmetry_of_merit_and_demerit:
  fixes sodomEvent blessing :: "'e"
    and temporalPenalty temporalReward :: "'e \<Rightarrow> bool"
    and opposite :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "temporalPenalty sodomEvent"
    "opposite sodomEvent blessing"
    "\<forall> x y. temporalPenalty x \<longrightarrow> opposite x y \<longrightarrow> temporalReward y"
  shows "temporalReward blessing"
  using assms by blast

lemma a_temporal_affliction_can_have_a_medicinal_office_for_a_person_it_helps_toward_the_final_end:
  fixes pilgrim offender :: "'p"
    and suffers helpsTowardEnd medicine punitive :: "'p \<Rightarrow> bool"
  assumes "suffers pilgrim \<and> suffers offender"
    "helpsTowardEnd pilgrim \<and> \<not> helpsTowardEnd offender"
    "\<forall> p. suffers p \<longrightarrow> helpsTowardEnd p \<longrightarrow> medicine p"
    "\<forall> p. suffers p \<longrightarrow> \<not> helpsTowardEnd p \<longrightarrow> punitive p"
  shows "(medicine pilgrim \<and> punitive offender) \<and> pilgrim \<noteq> offender"
  using assms by metis

lemma the_shared_temporal_experience_of_the_just_and_unjust_cannot_by_itself_identify_the_bearers_righteousness:
  fixes justPerson unjustPerson :: "'p"
    and event :: "'g"
    and righteous :: "'p \<Rightarrow> bool"
    and undergoes :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
  assumes "undergoes justPerson event \<and> undergoes unjustPerson event"
    "righteous justPerson \<and> \<not> righteous unjustPerson"
  shows "(righteous justPerson \<and> undergoes justPerson event) \<and> \<not> (\<forall> p. undergoes p event \<longrightarrow> righteous p)"
  using assms by blast

lemma the_same_outward_event_can_be_ordered_to_beatitude_in_one_life_and_lack_that_end_in_another:
  fixes justPerson unjustPerson :: "'p"
    and occurrence :: "'e"
    and experiences leadsToEnd :: "'p \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "experiences justPerson occurrence \<and> experiences unjustPerson occurrence"
    "leadsToEnd justPerson occurrence \<and> \<not> leadsToEnd unjustPerson occurrence"
  shows "(experiences justPerson occurrence \<and> experiences unjustPerson occurrence) \<and> \<not> (\<forall> p q e. experiences p e \<longrightarrow> experiences q e \<longrightarrow> (leadsToEnd p e \<longleftrightarrow> leadsToEnd q e))"
  using assms by blast

lemma a_finite_good_considered_as_a_local_reward_differs_from_its_possible_role_in_good_works_leading_to_beatitude:
  fixes localGood aid :: "'g"
    and servesLocal qualifiedReturn ultimate temporal helpsVirtue leadsToBeatitude :: "'g \<Rightarrow> bool"
  assumes "temporal localGood"
    "servesLocal localGood"
    "\<forall> g. servesLocal g \<longrightarrow> qualifiedReturn g"
    "\<forall> g. temporal g \<longrightarrow> \<not> ultimate g"
    "temporal aid \<and> helpsVirtue aid"
    "\<forall> g. helpsVirtue g \<longrightarrow> leadsToBeatitude g"
  shows "(qualifiedReturn localGood \<and> \<not> ultimate localGood) \<and> leadsToBeatitude aid \<and> \<not> ultimate aid"
proof -
  note localReward = temporal_goods_can_be_rewards_under_a_qualified_end[where g=localGood and servesParticularEnd=servesLocal and qualifiedReward=qualifiedReturn and ultimateReward=ultimate and temporal=temporal, OF assms(1-4)]
  from localReward assms(4-6) show ?thesis by blast
qed

end
