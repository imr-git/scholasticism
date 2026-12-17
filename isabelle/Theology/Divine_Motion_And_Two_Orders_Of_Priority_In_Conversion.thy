theory Divine_Motion_And_Two_Orders_Of_Priority_In_Conversion
  imports Moral_Justification Reparation_Between_Persons_And_The_Will_That_Chooses_It
begin

lemma locating_all_displeasure_at_the_origin_of_penitence_in_charity_would_put_love_at_its_first_affective_origin:
  fixes initial :: "'a"
    and displeasure fromCharity firstAffective :: "'a \<Rightarrow> bool"
  assumes "displeasure initial"
    "\<forall> a. displeasure a \<longrightarrow> fromCharity a"
    "firstAffective initial"
  shows "firstAffective initial \<and> fromCharity initial"
  using assms by blast

lemma a_person_can_first_avoid_a_fault_for_its_penalty_and_only_later_reject_it_as_offensive_or_base:
  fixes fear love :: "'t"
    and avoidsPenalty hatesOffense :: "'t \<Rightarrow> bool"
  assumes "avoidsPenalty fear \<and> \<not> hatesOffense fear"
    "hatesOffense love"
  shows "(avoidsPenalty fear \<and> hatesOffense love) \<and> fear \<noteq> love \<and> \<not> (\<forall> t. avoidsPenalty t \<longrightarrow> hatesOffense t)"
  using assms by metis

lemma if_the_approach_of_the_kingdom_were_exclusively_a_promise_of_reward_the_summons_would_point_only_to_hope:
  fixes announcement :: "'m"
    and promisedReward motiveOfHope excludesFear :: "'m \<Rightarrow> bool"
  assumes "promisedReward announcement"
    "\<forall> m. promisedReward m \<longrightarrow> motiveOfHope m"
    "\<forall> m. motiveOfHope m \<longrightarrow> excludesFear m"
  shows "motiveOfHope announcement \<and> excludesFear announcement"
  using assms by blast

lemma the_coming_of_the_same_king_can_give_grounds_for_hope_of_reward_and_for_fear_of_judgment:
  fixes coming :: "'e"
    and rewards judges groundsHope groundsFear :: "'e \<Rightarrow> bool"
  assumes "rewards coming \<and> judges coming"
    "\<forall> e. rewards e \<longrightarrow> groundsHope e"
    "\<forall> e. judges e \<longrightarrow> groundsFear e"
  shows "(groundsHope coming \<and> groundsFear coming) \<and> \<not> (\<forall> e. groundsHope e \<longrightarrow> \<not> groundsFear e)"
  using assms by blast

lemma divine_authorship_of_conversion_would_exclude_fear_only_if_a_human_fear_could_not_itself_be_divinely_moved:
  fixes conversion :: "'e"
    and fromGod fromFear :: "'e \<Rightarrow> bool"
  assumes "fromGod conversion"
    "\<forall> e. fromGod e \<longrightarrow> \<not> fromFear e"
  shows "\<not> fromFear conversion"
  using assms by blast

lemma a_motion_of_fear_can_mediate_the_divine_conversion_of_the_heart:
  fixes divine fear penance :: "'a"
    and moves causesThrough :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "moves divine fear"
    "moves fear penance"
    "\<forall> x y z. moves x y \<longrightarrow> moves y z \<longrightarrow> causesThrough x z"
  shows "causesThrough divine penance \<and> moves fear penance"
  using assms by blast

lemma the_alternative_text_of_isaiah_gives_an_explicit_connection_between_fear_and_a_saving_birth_that_the_other_latin_wording_does_not_supply:
  fixes alternative ordinary :: "'t"
    and penance :: "'a"
    and birth savingFruit namesFear :: "'t \<Rightarrow> bool"
    and underReading :: "'t \<Rightarrow> 'a \<Rightarrow> bool"
    and beginsInFear salutary :: "'a \<Rightarrow> bool"
  assumes "birth alternative \<and> savingFruit alternative \<and> namesFear alternative"
    "birth ordinary \<and> \<not> savingFruit ordinary"
    "underReading alternative penance"
    "\<forall> t x. underReading t x \<longrightarrow> savingFruit t \<longrightarrow> namesFear t \<longrightarrow> beginsInFear x"
    "\<forall> x. underReading alternative x \<longrightarrow> salutary x"
  shows "(beginsInFear penance \<and> salutary penance) \<and> alternative \<noteq> ordinary \<and> \<not> (\<forall> t. birth t \<longrightarrow> savingFruit t)"
proof -
  note h = isaiahs_birth_image_supplies_the_stated_beginning_of_penance_under_the_reading_lombard_quotes[where quotation=alternative and clementine=ordinary and penance=penance and birthImage=birth and namesSavingFruit=savingFruit and explicitlyFromFear=namesFear and underReading=underReading and beginsInFear=beginsInFear, OF assms(1-4)]
  from h assms(3,5) show ?thesis by blast
qed

lemma the_originating_motion_of_grace_and_faith_precede_servile_fear_in_the_explanation_while_filial_fear_is_the_nearest_principle_of_amendment:
  fixes divine faith servile hope love filial amendment :: "nat"
  assumes "divine < faith"
    "faith < servile"
    "servile < hope"
    "hope < love"
    "love < filial"
    "filial < amendment"
  shows "(divine < servile \<and> servile < filial) \<and> love < amendment"
proof -
  have h: "servile < filial \<and> love < amendment" by (rule initial_servile_fear_can_precede_the_filial_fear_immediately_ordered_to_reparation[where servile=servile and hope=hope and charity=love and filial=filial and amendment=amendment, OF assms(3-6)])
  from h assms(1,2) show ?thesis by arith
qed

lemma taking_the_gloss_at_matthew_three_to_assert_unqualified_priority_would_put_penance_before_every_other_virtue:
  fixes penance :: "'h"
    and firstInAmendment firstInEveryOrder :: "'h \<Rightarrow> bool"
  assumes "firstInAmendment penance"
    "\<forall> h. firstInAmendment h \<longrightarrow> firstInEveryOrder h"
  shows "firstInEveryOrder penance"
  using assms by blast

lemma first_in_time_among_the_corresponding_moral_acts_does_not_entail_first_in_the_order_of_explanation:
  fixes penance :: "'h"
    and firstInRecovery dependsOnLove naturallyFirst :: "'h \<Rightarrow> bool"
  assumes "firstInRecovery penance"
    "dependsOnLove penance"
    "\<forall> h. naturallyFirst h \<longrightarrow> \<not> dependsOnLove h"
  shows "(firstInRecovery penance \<and> \<not> naturallyFirst penance) \<and> \<not> (\<forall> h. firstInRecovery h \<longrightarrow> naturallyFirst h)"
  using assms by blast

lemma generalizing_the_order_of_departure_and_arrival_in_a_journey_would_put_aversion_to_sin_before_every_approach_to_good:
  fixes repentance approach :: "'a"
    and leavesEvil approachesGood :: "'a \<Rightarrow> bool"
    and prior :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "leavesEvil repentance"
    "approachesGood approach"
    "\<forall> a b. leavesEvil a \<longrightarrow> approachesGood b \<longrightarrow> prior a b"
  shows "prior repentance approach"
  using assms by blast

lemma the_end_can_be_first_in_intention_even_when_departure_comes_before_arrival_in_execution:
  fixes departure arrival :: "'a"
    and temporal intentional :: "'a \<Rightarrow> nat"
  assumes "temporal departure < temporal arrival"
    "intentional arrival < intentional departure"
  shows "(temporal departure < temporal arrival \<and> intentional arrival < intentional departure) \<and> \<not> (\<forall> a b. temporal a < temporal b \<longrightarrow> intentional a < intentional b)"
  using assms by (meson less_asym)

lemma the_obstacle_of_prior_sin_would_require_temporal_priority_for_penance_if_every_removal_had_to_precede_every_entry_by_a_distinct_instant:
  fixes detestation infusion :: "'t"
    and removes entry :: "'t \<Rightarrow> bool"
    and before :: "'t \<Rightarrow> 't \<Rightarrow> bool"
  assumes "removes detestation"
    "entry infusion"
    "\<forall> a b. removes a \<longrightarrow> entry b \<longrightarrow> before a b"
  shows "before detestation infusion"
  using assms by blast

lemma the_acts_of_faith_and_detestation_can_share_one_instant_while_the_first_has_priority_in_the_account_of_justification:
  fixes instant :: "nat"
  shows "\<exists>time_of :: justification_moment \<Rightarrow> nat. (\<forall>m. time_of m = instant) \<and> natural_order justification_moment.Faith < natural_order justification_moment.Detestation"
proof -
  note h = natural_priority_is_compatible_with_simultaneity[where t=instant]
  from h show ?thesis by blast
qed

lemma having_an_explanatory_principle_in_faith_hope_and_charity_excludes_absolute_priority_among_virtues:
  fixes penance faith :: "'h"
    and dependsOn :: "'h \<Rightarrow> 'h \<Rightarrow> bool"
    and first :: "'h \<Rightarrow> bool"
  assumes "dependsOn penance faith"
    "\<forall> h. first h \<longrightarrow> \<not> (\<exists> x. dependsOn h x)"
  shows "\<not> first penance"
  using assms by blast

lemma the_simultaneous_infusion_of_charity_and_penance_leaves_room_for_an_earlier_disposition_and_for_a_distinct_order_of_reasons:
  fixes preparation love repentance :: "'a"
    and timeOf reasonOrder :: "'a \<Rightarrow> nat"
  assumes "timeOf preparation < timeOf love"
    "timeOf love = timeOf repentance"
    "reasonOrder love < reasonOrder repentance"
  shows "(timeOf love = timeOf repentance \<and> love \<noteq> repentance) \<and> timeOf preparation < timeOf repentance"
proof -
  have h: "timeOf love = timeOf repentance \<and> love \<noteq> repentance" by (rule simultaneity_in_justification_does_not_exclude_an_order_of_explanation[where love=love and penance=repentance and occursAt=timeOf and dependsOnPrior=reasonOrder, OF assms(2,3)])
  from h assms(1) show ?thesis by simp
qed

end
