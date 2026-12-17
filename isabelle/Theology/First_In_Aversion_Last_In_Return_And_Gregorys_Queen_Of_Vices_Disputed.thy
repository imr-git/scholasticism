theory First_In_Aversion_Last_In_Return_And_Gregorys_Queen_Of_Vices_Disputed
  imports Moral_Capital_Vices Perfect_Consent_The_Difficulty_Of_Detection_And_Two_Orders_Of_Gravity_Disputed
begin

lemma an_occasion_without_pride_defeats_priority_if_priority_means_presence_in_every_later_fault:
  fixes fault hasPride :: "'a \<Rightarrow> bool"
    and firstOnEveryOccasion :: "bool"
    and lapse :: "'a"
  assumes "fault lapse"
    "\<not> hasPride lapse"
    "firstOnEveryOccasion \<longrightarrow> (\<forall> a. fault a \<longrightarrow> hasPride a)"
  shows "\<not> firstOnEveryOccasion"
  using assms by blast

lemma calling_apostasy_the_beginning_of_pride_implies_an_earlier_distinct_offense_only_if_the_beginning_is_external:
  fixes begins externalTo :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and departure pride :: "'a"
  assumes "begins departure pride"
    "\<not> externalTo departure pride"
  shows "\<not> (\<forall> a b. begins a b \<longrightarrow> externalTo a b)"
  using assms by blast

lemma faiths_priority_among_virtues_transfers_to_its_opposite_only_if_generation_and_corruption_follow_one_order:
  fixes firstVirtue firstFault :: "'v \<Rightarrow> bool"
    and opposite :: "'v \<Rightarrow> 'v"
    and faith :: "'v"
  assumes "firstVirtue faith"
  shows "(\<forall> v. firstVirtue v \<longrightarrow> firstFault (opposite v)) \<longrightarrow> firstFault (opposite faith)"
  using assms by blast

lemma a_history_of_worsening_excludes_firstness_only_when_the_principle_is_taken_as_chronologically_first:
  fixes firstByForm firstInTime :: "'a \<Rightarrow> bool"
    and pride :: "'a"
  assumes "firstByForm pride"
    "\<not> firstInTime pride"
  shows "\<not> (\<forall> a. firstByForm a \<longrightarrow> firstInTime a)"
  by (rule priority_in_the_order_of_aversion_is_distinct_from_priority_in_time[where firstByForm=firstByForm and firstInTime=firstInTime and cause=pride, OF assms])

lemma imitating_courage_in_a_display_of_pride_does_not_make_that_display_identical_to_every_act_of_pride:
  fixes proud mimicsCourage :: "'a \<Rightarrow> bool"
    and display other :: "'a"
  assumes "proud display \<and> mimicsCourage display"
    "proud other \<and> \<not> mimicsCourage other"
  shows "(\<exists> a. proud a \<and> mimicsCourage a) \<and> \<not> (\<forall> a. proud a \<longrightarrow> mimicsCourage a)"
  using assms by blast

lemma sirachs_beginning_of_sin_remains_compatible_with_a_different_root_in_execution:
  fixes sought facilitates firstIntention rootExecution :: "'v \<Rightarrow> bool"
    and pride avarice :: "'v"
  assumes "sought pride"
    "facilitates avarice"
    "\<forall> v. sought v \<longrightarrow> firstIntention v"
    "\<forall> v. facilitates v \<longrightarrow> rootExecution v"
  shows "firstIntention pride \<and> rootExecution avarice"
  by (rule the_root_in_execution_differs_from_the_beginning_in_intention[where endSought=sought and suppliesMeans=facilitates and firstInIntention=firstIntention and rootInExecution=rootExecution and pride=pride and avarice=avarice, OF assms])

lemma a_kind_by_kind_possible_origin_preserves_occasions_in_which_the_fault_did_not_arise_from_pride:
  "\<exists>prideIn::bool \<Rightarrow> bool \<Rightarrow> bool. (\<forall>k. \<exists>t. prideIn k t) \<and> \<not> (\<forall>k t. prideIn k t)"
  by (rule possible_pride_in_every_kind_does_not_make_every_instance_proud)

lemma a_first_constituent_under_the_description_of_aversion_can_belong_to_pride_itself:
  fixes firstPart :: "'p \<Rightarrow> 'v \<Rightarrow> bool"
    and belongs :: "'p \<Rightarrow> 'v \<Rightarrow> bool"
    and rejection :: "'p"
    and pride :: "'v"
  assumes "firstPart rejection pride"
    "\<forall> p v. firstPart p v \<longrightarrow> belongs p v"
  shows "\<exists> p. firstPart p pride \<and> belongs p pride"
  using assms by blast

lemma the_first_element_in_an_order_of_formation_can_be_the_last_element_in_its_reverse: "rev (faith # remaining) = rev remaining @ [faith]" by simp

lemma a_fault_from_weakness_can_precede_the_pride_that_aggravates_a_later_fault:
  fixes earlier aggravates :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and weakness pride later :: "'a"
  assumes "earlier weakness pride"
    "aggravates pride later"
    "\<forall> a b. earlier a b \<longrightarrow> \<not> earlier b a"
  shows "aggravates pride later \<and> \<not> earlier pride weakness"
  using assms by blast

lemma the_appearance_of_courage_can_serve_a_prior_purpose_of_gaining_esteem:
  fixes imitates aimsAt :: "'a \<Rightarrow> 'g \<Rightarrow> bool"
    and display :: "'a"
    and courage esteem :: "'g"
  assumes "imitates display courage"
    "aimsAt display esteem"
    "courage \<noteq> esteem"
  shows "\<exists> a g h. imitates a g \<and> aimsAt a h \<and> g \<noteq> h"
  using assms by blast

lemma isidore_and_cassian_may_include_pride_among_coordinate_heads_when_it_is_considered_as_a_special_fault:
  fixes cassian gregory :: "'v \<Rightarrow> bool"
    and pride :: "'v"
  assumes "cassian pride"
    "\<not> gregory pride"
  shows "\<not> (\<forall> v. cassian v \<longleftrightarrow> gregory v)"
  using assms by blast

lemma seeking_excellence_and_seeking_the_manifestation_of_excellence_requires_two_descriptions_of_the_goal:
  fixes seeksRenown servesVainglory :: "'a \<Rightarrow> bool"
    and boast disobedience :: "'a"
  assumes "seeksRenown boast"
    "seeksRenown disobedience"
    "\<forall> a. seeksRenown a \<longrightarrow> servesVainglory a"
  shows "servesVainglory boast \<and> servesVainglory disobedience"
  by (rule manifested_excellence_can_become_an_end_organizing_many_other_faults[where aimsAtRecognition=seeksRenown and servesVainglory=servesVainglory and boasting=boast and disobedience=disobedience, OF assms])

lemma envys_capital_status_transfers_to_its_cause_only_if_every_cause_of_a_capital_vice_is_also_listed:
  fixes causes :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and listed :: "'v \<Rightarrow> bool"
    and pride envy :: "'v"
  assumes "causes pride envy"
    "listed envy"
  shows "(\<forall> a b. causes a b \<longrightarrow> listed b \<longrightarrow> listed a) \<longrightarrow> listed pride"
  using assms by blast

lemma gregorys_exclusion_from_the_subordinate_list_agrees_with_his_assignment_of_universal_influence:
  fixes generallyInfluential listed :: "'v \<Rightarrow> bool"
    and pride :: "'v"
  assumes "generallyInfluential pride"
    "\<not> listed pride"
  shows "\<exists> v. generallyInfluential v \<and> \<not> listed v"
  by (rule a_common_influence_can_be_classified_outside_the_list_of_particular_capital_vices[where generallyInfluential=generallyInfluential and listedAsSubordinateCapital=listed and pride=pride, OF assms])

lemma a_person_can_seek_private_preeminence_without_seeking_its_public_manifestation:
  fixes seeksExcellence seeksRecognition :: "'a \<Rightarrow> bool"
    and privateAspiration :: "'a"
  assumes "seeksExcellence privateAspiration"
    "\<not> seeksRecognition privateAspiration"
  shows "\<not> (\<forall> a. seeksExcellence a \<longrightarrow> seeksRecognition a)"
  using assms by blast

lemma a_cause_of_a_subordinate_head_can_stand_above_its_position_in_the_hierarchy:
  fixes generates :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and listed :: "'v \<Rightarrow> bool"
    and pride envy :: "'v"
  assumes "generates pride envy"
    "listed envy"
    "\<not> listed pride"
  shows "\<not> (\<forall> a b. generates a b \<longrightarrow> listed b \<longrightarrow> listed a)"
  using assms by blast

end
