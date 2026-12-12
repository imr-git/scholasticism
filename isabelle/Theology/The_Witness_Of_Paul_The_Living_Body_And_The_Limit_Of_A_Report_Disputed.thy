theory The_Witness_Of_Paul_The_Living_Body_And_The_Limit_Of_A_Report_Disputed
  imports Lombard_Degrees_Of_Beatitude_And_Final_Will_Arguments The_End_Desired_The_Power_Of_Love_And_The_Third_Heaven_Disputed
begin

datatype time_of_pauline_report = RaptureTime | TestimonyTime
fun living_at :: "bool \<Rightarrow> time_of_pauline_report \<Rightarrow> bool" where
 "living_at state RaptureTime=state" | "living_at state TestimonyTime=True"

lemma the_object_seen_after_resurrection_and_in_a_passing_rapture_can_be_the_same_while_the_sensory_operations_differ:
  fixes seen :: "'e \<Rightarrow> 'o"
    and sensesActive :: "'e \<Rightarrow> bool"
    and risen passingVision :: "'e"
  assumes "seen risen = seen passingVision"
    "sensesActive risen"
    "\<not> sensesActive passingVision"
  shows "risen \<noteq> passingVision \<and> \<not> (\<forall> a b. seen a = seen b \<longrightarrow> (sensesActive a \<longleftrightarrow> sensesActive b))"
  using assms by metis

lemma the_wayfarer_description_of_christ_does_not_locate_a_defect_in_his_intellectual_vision:
  fixes possessed expected :: "'g \<Rightarrow> bool"
    and vision impassibility :: "'g"
  assumes "possessed vision"
    "expected impassibility"
    "\<forall> g. expected g \<longrightarrow> \<not> possessed g"
  shows "vision \<noteq> impassibility"
  by (rule the_two_respects_in_christ_allow_present_fruition_and_an_expected_bodily_good[where possessed=possessed and expected=expected and vision=vision and impassibility=impassibility, OF assms])

lemma later_remembrance_of_what_was_seen_does_not_establish_simultaneous_sensory_attention_during_the_vision:
  fixes sees attending remembers :: "'t \<Rightarrow> bool"
    and thenTime nowTime :: "'t"
  assumes "sees thenTime"
    "\<not> attending thenTime"
    "remembers nowTime \<and> \<not> sees nowTime"
  shows "thenTime \<noteq> nowTime \<and> remembers nowTime \<and> \<not> (\<forall> t. sees t \<longrightarrow> attending t)"
  using assms by metis

lemma augustines_disjunction_about_withdrawal_is_compatible_with_the_living_examples_of_moses_and_paul:
  fixes moses paul :: "'p"
    and living sees senses :: "'p \<Rightarrow> bool"
  assumes "(living moses \<and> sees moses) \<and> (living paul \<and> sees paul)"
    "\<forall> p. senses p \<longrightarrow> \<not> sees p"
  shows "(living moses \<and> \<not> senses moses) \<and> (living paul \<and> \<not> senses paul)"
  by (rule a_rapture_while_living_preserves_the_exclusion_of_vision_in_ordinary_sensory_activity[where moses=moses and paul=paul and living=living and sees=sees and usesSenses=senses, OF assms])

lemma a_shared_object_does_not_entail_the_same_overflow_of_intellectual_vision_into_the_senses:
  fixes seen :: "'e \<Rightarrow> 'o"
    and sensesActive :: "'e \<Rightarrow> bool"
    and risen passingVision :: "'e"
  assumes "seen risen = seen passingVision"
    "sensesActive risen"
    "\<not> sensesActive passingVision"
  shows "risen \<noteq> passingVision \<and> \<not> (\<forall> a b. seen a = seen b \<longrightarrow> (sensesActive a \<longleftrightarrow> sensesActive b))"
  by (rule the_object_seen_after_resurrection_and_in_a_passing_rapture_can_be_the_same_while_the_sensory_operations_differ[where seen=seen and sensesActive=sensesActive and risen=risen and passingVision=passingVision, OF assms])

lemma christs_bodily_passibility_supplies_no_argument_against_his_habitual_intellectual_light:
  fixes possessed expected :: "'g \<Rightarrow> bool"
    and vision impassibility :: "'g"
  assumes "possessed vision"
    "expected impassibility"
    "\<forall> g. expected g \<longrightarrow> \<not> possessed g"
  shows "vision \<noteq> impassibility"
  by (rule the_wayfarer_description_of_christ_does_not_locate_a_defect_in_his_intellectual_vision[where possessed=possessed and expected=expected and vision=vision and impassibility=impassibility, OF assms])

lemma recollection_can_use_images_after_an_intellectual_act_has_ceased:
  fixes sees attending remembers :: "'t \<Rightarrow> bool"
    and thenTime nowTime :: "'t"
  assumes "sees thenTime"
    "\<not> attending thenTime"
    "remembers nowTime \<and> \<not> sees nowTime"
  shows "thenTime \<noteq> nowTime \<and> remembers nowTime \<and> \<not> (\<forall> t. sees t \<longrightarrow> attending t)"
  by (rule later_remembrance_of_what_was_seen_does_not_establish_simultaneous_sensory_attention_during_the_vision[where sees=sees and attending=attending and remembers=remembers and thenTime=thenTime and nowTime=nowTime, OF assms])

lemma being_on_the_way_as_a_standing_condition_is_compatible_with_a_particular_act_of_sight:
  fixes onWay sees ordinaryFaithAct :: "'t \<Rightarrow> bool"
    and rapture :: "'t"
  assumes "onWay rapture"
    "sees rapture"
    "\<forall> t. sees t \<longrightarrow> \<not> ordinaryFaithAct t"
  shows "onWay rapture \<and> \<not> ordinaryFaithAct rapture \<and> \<not> (\<forall> t. onWay t \<longrightarrow> ordinaryFaithAct t)"
  using assms by blast

lemma the_ordinary_reach_of_a_power_cannot_by_itself_exclude_a_received_elevation_beyond_it:
  fixes native given extraordinary :: "'e \<Rightarrow> bool"
    and actOfKnowing :: "'e"
  assumes "given actOfKnowing"
    "extraordinary actOfKnowing"
    "\<forall> e. native e \<longrightarrow> \<not> extraordinary e"
  shows "\<exists> e. given e \<and> \<not> native e"
  by (rule an_external_elevation_can_exceed_the_subjects_natural_mode[where extrinsicallyRaised=given and exceedsNaturalMode=extraordinary and ordinarySelfMotion=native and ascent=actOfKnowing, OF assms])

lemma withdrawal_of_deliberate_attention_and_continuing_bodily_life_can_belong_to_one_state:
  fixes suspended informs dead naturalLife :: "'e \<Rightarrow> bool"
    and livingCase :: "'e"
  assumes "suspended livingCase"
    "informs livingCase"
    "\<forall> e. dead e \<longrightarrow> \<not> informs e"
    "\<forall> e. informs e \<longrightarrow> naturalLife e"
  shows "naturalLife livingCase \<and> \<not> (\<forall> e. suspended e \<longrightarrow> dead e)"
proof
 show "naturalLife livingCase" using assms(2,4) by blast
 show "\<not>(\<forall>e. suspended e \<longrightarrow> dead e)" by (rule suspension_of_sensory_operation_need_not_mean_cessation_of_bodily_life[where sensesSuspended=suspended and soulInformsBody=informs and dead=dead and episode=livingCase, OF assms(1-3)])
qed

lemma augustines_letter_to_paulina_allows_a_living_case_and_so_denies_the_necessity_of_death_for_vision:
  fixes vision dead possible :: "'e \<Rightarrow> bool"
    and livingCase :: "'e"
  assumes "possible livingCase \<and> vision livingCase \<and> \<not> dead livingCase"
  shows "\<not> (\<forall> e. possible e \<longrightarrow> vision e \<longrightarrow> dead e)"
  using assms by blast

lemma paul_can_be_absent_by_state_while_his_present_act_is_vision:
  fixes onWay sees ordinaryFaithAct :: "'t \<Rightarrow> bool"
    and rapture :: "'t"
  assumes "onWay rapture"
    "sees rapture"
    "\<forall> t. sees t \<longrightarrow> \<not> ordinaryFaithAct t"
  shows "onWay rapture \<and> \<not> ordinaryFaithAct rapture \<and> \<not> (\<forall> t. onWay t \<longrightarrow> ordinaryFaithAct t)"
  by (rule being_on_the_way_as_a_standing_condition_is_compatible_with_a_particular_act_of_sight[where onWay=onWay and sees=sees and ordinaryFaithAct=ordinaryFaithAct and rapture=rapture, OF assms])

lemma what_an_embodied_faculty_cannot_do_naturally_does_not_exhaust_what_it_can_receive:
  fixes native given extraordinary :: "'e \<Rightarrow> bool"
    and actOfKnowing :: "'e"
  assumes "given actOfKnowing"
    "extraordinary actOfKnowing"
    "\<forall> e. native e \<longrightarrow> \<not> extraordinary e"
  shows "\<exists> e. given e \<and> \<not> native e"
  by (rule the_ordinary_reach_of_a_power_cannot_by_itself_exclude_a_received_elevation_beyond_it[where native=native and given=given and extraordinary=extraordinary and actOfKnowing=actOfKnowing, OF assms])

lemma the_operation_of_nutritive_life_need_not_compete_for_the_attention_given_to_intellectual_vision:
  fixes suspended informs dead naturalLife :: "'e \<Rightarrow> bool"
    and livingCase :: "'e"
  assumes "suspended livingCase"
    "informs livingCase"
    "\<forall> e. dead e \<longrightarrow> \<not> informs e"
    "\<forall> e. informs e \<longrightarrow> naturalLife e"
  shows "naturalLife livingCase \<and> \<not> (\<forall> e. suspended e \<longrightarrow> dead e)"
  by (rule withdrawal_of_deliberate_attention_and_continuing_bodily_life_can_belong_to_one_state[where suspended=suspended and informs=informs and dead=dead and naturalLife=naturalLife and livingCase=livingCase, OF assms])

lemma being_able_to_name_a_person_now_does_not_determine_the_persons_bodily_state_fourteen_years_earlier:
 "(\<forall>state. living_at state TestimonyTime) \<and> \<not> determined_by (\<lambda>state. living_at state TestimonyTime) (\<lambda>state. living_at state RaptureTime)"
 proof
  show "\<forall>state. living_at state TestimonyTime" by simp
  show "\<not> determined_by (\<lambda>state. living_at state TestimonyTime) (\<lambda>state. living_at state RaptureTime)"
   by (rule one_unchanged_observation_cannot_determine_two_opposite_futures[where first=True and second=False], simp_all)
 qed

lemma knowing_the_object_of_a_vision_does_not_supply_an_infallible_test_for_the_souls_union_with_the_body:
 "\<not> determined_by (\<lambda>_::bool. True) id"
 by (rule the_same_report_of_rapture_can_leave_the_bodily_state_undetermined)

lemma seeing_the_same_object_as_the_blessed_does_not_impart_every_further_fact_available_in_the_fulfilled_mode:
  fixes knows :: "'p \<Rightarrow> 'c \<Rightarrow> bool"
    and blessed paul :: "'p"
    and commonObject bodilyState :: "'c"
  assumes "knows paul commonObject \<and> knows blessed commonObject"
    "\<not> knows paul bodilyState"
    "knows blessed bodilyState"
  shows "commonObject \<noteq> bodilyState \<and> \<not> (\<forall> c. knows blessed c \<longrightarrow> knows paul c)"
  using assms by metis

lemma pauls_explicit_distinction_between_his_report_and_his_ignorance_is_consistent_in_two_bodily_histories:
 "\<not> determined_by (\<lambda>_::bool. True) id"
 by (rule knowing_the_object_of_a_vision_does_not_supply_an_infallible_test_for_the_souls_union_with_the_body)

lemma the_present_tense_of_i_know_a_man_cannot_by_itself_settle_the_past_union_of_soul_and_body:
 "\<not> determined_by (\<lambda>state. living_at state TestimonyTime) (\<lambda>state. living_at state RaptureTime)"
 by (rule conjunct2[OF being_able_to_name_a_person_now_does_not_determine_the_persons_bodily_state_fourteen_years_earlier])

lemma an_incorporeal_object_known_in_the_third_heaven_can_leave_the_question_of_bodily_separation_open:
 "\<not> determined_by (\<lambda>_::bool. True) id"
 by (rule knowing_the_object_of_a_vision_does_not_supply_an_infallible_test_for_the_souls_union_with_the_body)

lemma augustines_limit_on_unembodied_attention_and_pauls_ignorance_distinguish_modes_of_vision_with_a_common_object:
  fixes separated reunited :: "'s"
    and unsettled limited :: "'s \<Rightarrow> bool"
    and knows :: "'p \<Rightarrow> 'c \<Rightarrow> bool"
    and blessed paul :: "'p"
    and object bodilyState :: "'c"
  assumes "unsettled separated"
    "\<forall> s. unsettled s \<longrightarrow> limited s"
    "\<not> limited reunited"
    "knows paul object \<and> knows blessed object"
    "\<not> knows paul bodilyState"
    "knows blessed bodilyState"
  shows "((limited separated \<and> \<not> limited reunited) \<and> separated \<noteq> reunited) \<and> (object \<noteq> bodilyState \<and> \<not> (\<forall> c. knows blessed c \<longrightarrow> knows paul c))"
proof
 show "(limited separated \<and> \<not> limited reunited) \<and> separated\<noteq>reunited"
  by (rule the_natural_desire_to_animate_ones_body_is_a_proposed_explanation_of_a_limit_on_unembodied_contemplation[where separated=separated and reunited=reunited and unsettledAptitude=unsettled and attentionLimited=limited, OF assms(1-3)])
 show "object\<noteq>bodilyState \<and> \<not>(\<forall>c. knows blessed c \<longrightarrow> knows paul c)"
  by (rule seeing_the_same_object_as_the_blessed_does_not_impart_every_further_fact_available_in_the_fulfilled_mode[where knows=knows and blessed=blessed and paul=paul and commonObject=object and bodilyState=bodilyState, OF assms(4-6)])
qed

end
