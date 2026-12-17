theory Uprightness_The_Divided_Work_And_The_Three_Stages_Of_Freedom_Disputed
  imports States_And_Offices The_Two_Sisters_The_Measure_Of_Merit_And_The_Order_Of_Learning_Disputed
begin

datatype posture_case = WalkingCase | StandingCase | SittingCase | RecliningCase
fun upright_posture :: "posture_case \<Rightarrow> bool" where
 "upright_posture WalkingCase=True" | "upright_posture StandingCase=True" | "upright_posture _=False"
fun at_rest :: "posture_case \<Rightarrow> bool" where
 "at_rest WalkingCase=False" | "at_rest _=True"
lemma the_psalm_gloss_classifies_obedience_as_uprightness_before_the_objector_transfers_the_name_of_standing:
  fixes conforms upright inState :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "conforms person"
    "\<forall> p. conforms p \<longrightarrow> upright p"
    "\<forall> p. upright p \<longrightarrow> inState p"
  shows "upright person \<and> inState person"
  using assms by blast

lemma the_upright_person_who_walks_supplies_a_counterexample_to_uprightness_as_the_whole_account_of_standing:
  "(\<forall>p. (p=StandingCase) = (upright_posture p \<and> at_rest p)) \<and>
    (\<exists>p. upright_posture p \<and> p\<noteq>StandingCase)"
proof
  show "\<forall>p. (p=StandingCase) = (upright_posture p \<and> at_rest p)"
  proof
    fix p
    show "(p=StandingCase) = (upright_posture p \<and> at_rest p)" by (cases p) simp_all
  qed
  show "\<exists>p. upright_posture p \<and> p\<noteq>StandingCase" by (intro exI[where x=WalkingCase]) simp
qed

lemma an_immovable_act_of_virtue_yields_a_state_only_if_stability_of_an_operation_determines_the_persons_condition:
  fixes doesAct :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
    and virtuous steady :: "'a \<Rightarrow> bool"
    and established :: "'p \<Rightarrow> bool"
    and agent :: "'p"
    and deed :: "'a"
  assumes "virtuous deed \<and> doesAct agent deed"
    "\<forall> a. virtuous a \<longrightarrow> steady a"
    "\<forall> p a. doesAct p a \<longrightarrow> steady a \<longrightarrow> established p"
  shows "established agent"
  using assms by blast

lemma resting_while_seated_and_resting_while_reclining_supply_two_distinct_counterexamples_to_immobility_alone:
  "\<exists>a b. a\<noteq>b \<and> at_rest a \<and> at_rest b \<and> a\<noteq>StandingCase \<and> b\<noteq>StandingCase"
  by (intro exI[where x=SittingCase] exI[where x=RecliningCase]) simp

lemma promotion_in_grade_can_leave_a_persons_standing_obligation_in_place:
  fixes grade :: "'t \<Rightarrow> 'g"
    and standing :: "'t \<Rightarrow> 's"
    and before afterward :: "'t"
  assumes "grade before \<noteq> grade afterward"
    "standing before = standing afterward"
  shows "\<not> (\<forall> s t. grade s \<noteq> grade t \<longrightarrow> standing s \<noteq> standing t)"
  using assms by blast

lemma a_free_person_who_performs_a_service_shows_why_work_and_standing_require_different_questions:
  fixes serves free bound :: "'p \<Rightarrow> bool"
    and helper :: "'p"
  assumes "serves helper"
    "free helper"
    "\<forall> p. free p \<longrightarrow> \<not> bound p"
  shows "\<not> (\<forall> p. serves p \<longrightarrow> bound p)"
  by (rule an_act_of_service_does_not_by_itself_fix_the_agents_state[where serves=serves and free=free and heldInServitude=bound and helper=helper, OF assms])

lemma the_canonical_rule_concerning_an_appeal_interprets_status_as_the_personal_condition_at_issue:
  fixes capital concernsStatus inPerson :: "'c \<Rightarrow> bool"
    and trial caseOfLiberty :: "'c"
  assumes "capital trial \<and> \<not> concernsStatus trial"
    "concernsStatus caseOfLiberty"
    "\<forall> c. capital c \<or> concernsStatus c \<longrightarrow> inPerson c"
  shows "inPerson caseOfLiberty \<and> \<not> (\<forall> c. inPerson c \<longrightarrow> concernsStatus c)"
  using assms by blast

lemma unity_in_johns_prayer_excludes_division_in_the_common_end_without_identifying_every_office:
  fixes faith :: "'p \<Rightarrow> 'f"
    and office :: "'p \<Rightarrow> 'o"
    and first second :: "'p"
  assumes "faith first = faith second"
    "office first \<noteq> office second"
  shows "\<not> (\<forall> p q. faith p = faith q \<longrightarrow> office p = office q)"
  using assms by blast

lemma two_members_can_share_faith_and_charity_and_serve_each_other_in_distinct_offices:
  fixes office :: "'p \<Rightarrow> 'o"
    and serves sharedFaith charity :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and first second :: "'p"
  assumes "serves first second \<and> serves second first"
    "sharedFaith first second"
    "charity first second"
    "office first \<noteq> office second"
  shows "\<exists> p q. sharedFaith p q \<and> charity p q \<and> serves p q \<and> serves q p \<and> office p \<noteq> office q"
  using assms by blast

lemma efficiency_does_not_require_a_single_minister_to_be_capable_of_every_necessary_task:
  fixes canDo :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
    and first second :: "'p"
    and sight hearing :: "'a"
  assumes "canDo first sight"
    "canDo second hearing"
    "\<not> canDo first hearing"
  shows "(\<exists> p. canDo p sight) \<and> (\<exists> p. canDo p hearing) \<and> \<not> canDo first hearing"
  by (rule the_division_of_tasks_can_supply_a_community_with_work_beyond_any_one_member[where canPerform=canDo and first=first and second=second and firstTask=sight and secondTask=hearing, OF assms])

lemma pauls_eye_and_ear_give_the_same_distribution_of_capacities_as_the_earlier_two_speaker_example:
  "(\<forall>task :: bool. \<exists>memberOfBody :: bool. memberOfBody = task) \<and>
    \<not>(\<exists>memberOfBody :: bool. \<forall>task :: bool. memberOfBody = task)"
  by (rule every_language_can_be_spoken_in_a_church_whose_members_each_speak_only_their_own_language)

lemma resemblance_can_ground_one_bond_without_making_uniform_office_necessary_for_peace:
  fixes office :: "'p \<Rightarrow> 'o"
    and atPeace shareLove :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and first second :: "'p"
  assumes "shareLove first second"
    "\<forall> p q. shareLove p q \<longrightarrow> atPeace p q"
    "office first \<noteq> office second"
  shows "atPeace first second \<and> \<not> (\<forall> p q. atPeace p q \<longrightarrow> office p = office q)"
  using assms by blast

lemma shared_care_for_the_body_can_involve_members_with_different_assignments_in_the_same_public_good:
  fixes office :: "'p \<Rightarrow> 'a"
    and commonWork :: "'a \<Rightarrow> 'g \<Rightarrow> bool"
    and first second :: "'p"
    and good :: "'g"
  assumes "commonWork (office first) good"
    "commonWork (office second) good"
    "office first \<noteq> office second"
  shows "\<exists> a d. a \<noteq> d \<and> commonWork a good \<and> commonWork d good"
  using assms by blast

lemma the_queens_varied_adornment_in_the_psalm_gloss_can_refer_to_distinct_forms_of_goodness_in_one_church:
  fixes adorns :: "'g \<Rightarrow> 'c \<Rightarrow> bool"
    and teaching confession :: "'g"
    and queen :: "'c"
  assumes "adorns teaching queen"
    "adorns confession queen"
    "teaching \<noteq> confession"
  shows "\<not> (\<forall> a d. adorns a queen \<longrightarrow> adorns d queen \<longrightarrow> a = d)"
  using assms by blast

lemma infinitely_many_particular_actions_can_have_only_two_official_kinds:
  "(\<forall>k :: bool. \<forall>n :: nat. (k,n) \<noteq> (k,Suc n) \<and> fst (k,n) = fst (k,Suc n)) \<and>
    (\<forall>a :: bool \<times> nat. fst a = False \<or> fst a = True)" by simp

lemma classifying_an_act_by_its_formal_kind_identifies_distinct_performances_without_identifying_the_actions:
  "\<not>(\<forall>a b :: bool \<times> nat. fst a = fst b \<longrightarrow> a=b)"
proof
  assume h: "\<forall>a b :: bool \<times> nat. fst a = fst b \<longrightarrow> a=b"
  have witness: "(False,0::nat) \<noteq> (False,Suc 0) \<and> fst (False,0::nat)=fst (False,Suc 0)"
    using infinitely_many_particular_actions_can_have_only_two_official_kinds by blast
  from h witness show False by blast
qed

lemma two_classifications_using_acts_need_not_distinguish_persons_by_the_same_feature_of_an_act:
  fixes lifeFeature :: "'a \<Rightarrow> 'l"
    and officeFeature :: "'a \<Rightarrow> 'o"
    and privateStudy teaching :: "'a"
  assumes "lifeFeature privateStudy = lifeFeature teaching"
    "officeFeature privateStudy \<noteq> officeFeature teaching"
  shows "\<not> (\<forall> a d. lifeFeature a = lifeFeature d \<longrightarrow> officeFeature a = officeFeature d)"
  using assms by blast

lemma a_teachers_office_includes_a_relation_to_the_pupil_to_whom_the_teacher_communicates:
  fixes considers :: "'a \<Rightarrow> bool"
    and communicates :: "'a \<Rightarrow> 'p \<Rightarrow> bool"
    and lesson reflection :: "'a"
    and pupil :: "'p"
  assumes "considers lesson \<and> communicates lesson pupil"
    "considers reflection \<and> \<not> communicates reflection pupil"
  shows "(\<exists> a. considers a \<and> communicates a pupil) \<and> \<not> (\<forall> a. considers a \<longrightarrow> communicates a pupil)"
  using assms by blast

lemma sharing_an_office_does_not_force_equality_of_rank_even_if_both_can_be_described_through_actions:
  fixes office :: "'p \<Rightarrow> 'o"
    and grade :: "'p \<Rightarrow> 'g"
    and first second :: "'p"
  assumes "office first = office second"
    "grade first \<noteq> grade second"
  shows "\<not> (\<forall> p q. office p = office q \<longrightarrow> grade p = grade q)"
  by (rule difference_in_grade_can_persist_within_one_office[where office=office and grade=grade and first=first and second=second, OF assms])

lemma an_episcopal_appointment_can_confer_distinct_relations_of_office_grade_and_stable_obligation_on_one_person:
  fixes appointed higher bound office grade stateOfLife :: "'p \<Rightarrow> bool"
    and bishop :: "'p"
  assumes "appointed bishop \<and> higher bishop \<and> bound bishop"
    "\<forall> p. appointed p \<longrightarrow> office p"
    "\<forall> p. higher p \<longrightarrow> grade p"
    "\<forall> p. bound p \<longrightarrow> stateOfLife p"
  shows "office bishop \<and> grade bishop \<and> stateOfLife bishop"
  using assms by blast

lemma isidores_reading_of_office_in_terms_of_effecting_locates_the_comparison_in_the_work_assigned:
  fixes workOf :: "'o \<Rightarrow> 'a"
    and officeA officeB :: "'o"
  assumes "workOf officeA \<noteq> workOf officeB"
  shows "officeA \<noteq> officeB"
  using assms by metis

lemma a_threefold_scheme_for_charity_has_room_for_two_individual_degrees_that_also_have_one_stage_of_freedom:
  fixes stage :: "'d \<Rightarrow> 's"
    and first second :: "'d"
    and middle :: "'s"
  assumes "first \<noteq> second"
    "stage first = middle \<and> stage second = middle"
  shows "\<not> (\<forall> a d. stage a = stage d \<longrightarrow> a = d)"
  by (rule many_intermediate_degrees_refute_a_threefold_scheme_only_if_each_degree_must_be_a_different_stage[where stage=stage and first=first and second=second and middle=middle, OF assms])

lemma the_same_threefold_division_can_apply_to_spiritual_freedom_through_the_charity_by_which_it_is_gained:
  fixes charityStage freedomStage :: "'p \<Rightarrow> 's"
    and first second :: "'p"
  assumes "charityStage first \<noteq> charityStage second"
    "\<forall> p. freedomStage p = charityStage p"
  shows "freedomStage first \<noteq> freedomStage second"
  using assms by metis

lemma a_beginner_in_an_unrelated_skill_need_have_no_corresponding_change_in_spiritual_state:
  fixes beginning concernsFreedom :: "'a \<Rightarrow> bool"
    and craft :: "'a"
  assumes "beginning craft"
    "\<not> concernsFreedom craft"
  shows "\<not> (\<forall> a. beginning a \<longrightarrow> concernsFreedom a)"
  using assms by blast

lemma restricting_the_three_stages_to_the_pursuit_of_spiritual_freedom_excludes_a_merely_technical_beginning:
  fixes beginning frees spiritualBeginning :: "'a \<Rightarrow> bool"
    and skill :: "'a"
  assumes "beginning skill \<and> \<not> frees skill"
    "\<forall> a. spiritualBeginning a \<longleftrightarrow> beginning a \<and> frees a"
  shows "beginning skill \<and> \<not> spiritualBeginning skill"
  using assms by blast

lemma a_correlation_between_grade_and_state_in_one_case_does_not_merge_their_two_classifications:
  fixes condition :: "'p \<Rightarrow> 's"
    and rank :: "'p \<Rightarrow> 'g"
    and first second :: "'p"
  assumes "condition first = condition second"
    "rank first \<noteq> rank second"
  shows "\<not> (\<forall> p q. condition p = condition q \<longleftrightarrow> rank p = rank q)"
  using assms by blast

lemma a_difference_of_personal_condition_and_a_difference_of_grade_can_be_present_in_the_same_pair:
  fixes stateOfLife :: "'p \<Rightarrow> 's"
    and grade :: "'p \<Rightarrow> 'g"
    and first second :: "'p"
  assumes "stateOfLife first \<noteq> stateOfLife second"
    "grade first \<noteq> grade second"
  shows "\<exists> p q. stateOfLife p \<noteq> stateOfLife q \<and> grade p \<noteq> grade q"
  using assms by blast

lemma gregorys_middle_between_the_beginning_and_the_completion_has_the_same_order_structure_as_the_stages_of_charity:
  fixes advances :: "'s \<Rightarrow> 's \<Rightarrow> bool"
    and beginning growing completeStage :: "'s"
  assumes "advances beginning growing"
    "advances growing completeStage"
  shows "\<exists> s. advances beginning s \<and> advances s completeStage"
  by (rule augustines_image_of_birth_nourishment_and_strength_assigns_one_stage_between_origin_and_perfection[where nextInDescription=advances and nascent=beginning and strengthened=growing and mature=completeStage, OF assms])

end
