theory Aquinas_ThePrayerForFiveBrothersMonicasSilenceAndSamuelsAppearance
  imports Aquinas_AbrahamSeenFromAfarAndAugustineOnRapidReports Lombard_Degrees_Of_Beatitude_And_Final_Will_Arguments
begin

lemma concern_for_five_living_brothers_does_not_require_knowledge_of_each_present_event_in_their_lives:
  fixes brothersLive current :: "'fact"
    and knows concerns :: "'fact \<Rightarrow> bool"
    and seeksWarning :: "bool"
  assumes "knows brothersLive"
    "concerns current"
    "\<not> knows current"
    "seeksWarning"
  shows "(seeksWarning \<and> knows brothersLive) \<and> \<not> (\<forall> f. concerns f \<longrightarrow> knows f)"
  using knowing_ones_brothers_are_alive_does_not_include_knowing_all_their_present_affairs[where brothersLive=brothersLive and currentEvent=current and knows=knows and concernsBrothers=concerns, OF assms(1-3)] assms(4) by blast

lemma an_appearance_delivering_a_true_warning_does_not_by_itself_identify_the_person_who_supplied_the_warning:
  fixes warning dream :: "'appearance"
    and represents communicates subjectKnows :: "'appearance \<Rightarrow> bool"
  assumes "represents warning \<and> communicates warning"
    "represents dream \<and> communicates dream \<and> \<not> subjectKnows dream"
  shows "(\<exists> a. represents a \<and> communicates a) \<and> \<not> (\<forall> a. represents a \<longrightarrow> communicates a \<longrightarrow> subjectKnows a)"
  using assms by blast

lemma the_abolition_of_a_local_barrier_does_not_supply_an_earthly_event_with_the_relevant_intelligible_relation:
  fixes event :: "'event"
    and locallyBlocked determined naturallyKnown :: "'event \<Rightarrow> bool"
  assumes "\<not> locallyBlocked event"
    "\<not> determined event"
    "\<forall> e. naturallyKnown e \<longrightarrow> determined e"
  shows "(\<not> locallyBlocked event \<and> \<not> naturallyKnown event) \<and> \<not> (\<forall> e. \<not> locallyBlocked e \<longrightarrow> naturallyKnown e)"
  using assms by blast

lemma jobs_two_outcomes_for_his_children_can_both_escape_the_knowledge_of_the_dead_parent:
  fixes honor dishonor :: "'outcome"
    and happens known :: "'outcome \<Rightarrow> bool"
  assumes "happens honor \<or> happens dishonor"
    "\<not> known honor \<and> \<not> known dishonor"
  shows "(\<exists> e. happens e \<and> \<not> known e) \<and> \<not> (\<forall> e. happens e \<longrightarrow> known e)"
  using assms by blast

lemma an_earthly_event_outside_the_departed_souls_ordinary_associations_can_still_be_specially_disclosed:
  fixes event :: "'event"
    and natural determined revealed knownSomehow :: "'event \<Rightarrow> bool"
  assumes "\<forall> e. natural e \<longrightarrow> determined e"
    "\<not> determined event"
    "revealed event"
    "\<forall> e. revealed e \<longrightarrow> knownSomehow e"
  shows "(\<not> natural event \<and> knownSomehow event) \<and> \<not> (\<forall> e. knownSomehow e \<longrightarrow> natural e)"
  proof -
  have r: "\<not> natural event \<and> revealed event" using natural_knowledge_of_earthly_events_requires_a_determining_relation[where event=event and naturallyKnown=natural and determined=determined and revealed=revealed, OF assms(1-3)] .
  show ?thesis using r assms(4) by blast
qed

lemma the_interlinear_and_marginal_readings_of_abrahams_nonrecognition_in_isaiah_have_different_truth_conditions:
  fixes child :: "'descendant"
    and knowsConduct acknowledges imitates :: "'descendant \<Rightarrow> bool"
  assumes "knowsConduct child"
    "\<not> imitates child"
    "\<forall> c. acknowledges c \<longrightarrow> imitates c"
  shows "(knowsConduct child \<and> \<not> acknowledges child) \<and> \<not> (\<forall> c. \<not> acknowledges c \<longrightarrow> \<not> knowsConduct c)"
  using assms by blast

lemma monicas_failure_to_visit_excludes_the_conjunction_of_unrestricted_knowledge_and_unrestricted_liberty_to_console:
  fixes aware freeToVisit loving visits seesCalamity diesBefore :: "bool"
  assumes "loving"
    "aware \<longrightarrow> freeToVisit \<longrightarrow> loving \<longrightarrow> visits"
    "\<not> visits"
    "diesBefore \<longrightarrow> \<not> seesCalamity"
    "diesBefore"
  shows "\<not> (aware \<and> freeToVisit) \<and> \<not> seesCalamity \<and> (aware \<longrightarrow> \<not> freeToVisit)"
  using assms by blast

lemma gregorys_exception_for_the_blessed_requires_a_wider_disclosure_than_knowledge_of_petitions_relevant_to_help:
  fixes petition other :: "'event"
    and forJoy forAid :: "'event \<Rightarrow> bool"
  assumes "forAid petition"
    "\<not> forJoy other \<and> \<not> forAid other"
  shows "petition \<noteq> other \<and> (\<exists> narrow broad. narrow petition \<and> broad petition \<and> \<not> narrow other \<and> broad other)"
  proof -
  note ranges = the_saints_knowledge_of_petitions_relevant_to_their_help_requires_no_decision_about_an_unrelated_event[where petition=petition and other=other and servesJoy=forJoy and servesAid=forAid, OF assms]
  show ?thesis using ranges by blast
qed

lemma the_blessed_can_know_an_event_without_grieving_or_intervening_when_justice_does_not_call_for_intervention:
  fixes sorrowful :: "'event"
    and present knows grieves intervenes justiceCalls :: "'event \<Rightarrow> bool"
  assumes "present sorrowful"
    "\<forall> e. present e \<longrightarrow> knows e"
    "\<forall> e. intervenes e \<longrightarrow> justiceCalls e"
    "\<not> justiceCalls sorrowful"
    "\<not> grieves sorrowful"
  shows "(knows sorrowful \<and> \<not> intervenes sorrowful \<and> \<not> grieves sorrowful) \<and> \<not> (\<forall> e. knows e \<longrightarrow> intervenes e)"
  using assms by blast

lemma reciprocal_concern_for_the_living_and_the_dead_does_not_require_direct_access_to_their_current_state:
  fixes departed living :: "'person"
    and care knowsCondition :: "'person \<Rightarrow> bool"
  assumes "care departed \<and> \<not> knowsCondition departed"
    "care living"
  shows "(care departed \<and> care living) \<and> \<not> (\<forall> p. care p \<longrightarrow> knowsCondition p)"
  using assms by blast

lemma learning_a_past_earthly_event_from_a_new_arrival_or_a_messenger_need_not_be_contemporary_observation:
  fixes occurred delivered :: "nat"
    and observedAt learnedAt :: "nat \<Rightarrow> bool"
  assumes "occurred < delivered"
    "learnedAt delivered"
    "\<not> observedAt occurred"
  shows "(learnedAt delivered \<and> \<not> observedAt occurred) \<and> delivered \<noteq> occurred \<and> \<not> (learnedAt delivered \<longrightarrow> observedAt occurred)"
  using assms by auto

lemma eulogiuss_dream_of_augustine_excludes_the_universal_inference_from_an_apparitions_teaching_to_the_represented_persons_awareness:
  fixes dream :: "'vision"
    and instructive representsPerson aware :: "'vision \<Rightarrow> bool"
  assumes "instructive dream"
    "representsPerson dream"
    "\<not> aware dream"
  shows "(\<exists> v. instructive v \<and> representsPerson v \<and> \<not> aware v) \<and> \<not> (\<forall> v. instructive v \<longrightarrow> representsPerson v \<longrightarrow> aware v)"
  using assms by blast

lemma accepting_sirachs_witness_selects_samuel_himself_without_making_summoning_the_dead_a_natural_power:
  fixes acceptsSirach personal likeness magicalPower specialDispensation :: "bool"
  assumes "acceptsSirach \<longrightarrow> personal"
    "personal \<longrightarrow> specialDispensation"
    "specialDispensation \<longrightarrow> \<not> magicalPower"
    "\<not> personal \<longrightarrow> likeness"
  shows "(acceptsSirach \<longrightarrow> personal \<and> specialDispensation \<and> \<not> magicalPower) \<and> (\<not> personal \<longrightarrow> \<not> acceptsSirach \<and> likeness)"
  using assms by blast

lemma ignorance_can_follow_a_missing_determinate_relation_even_after_distance_has_been_eliminated_as_a_barrier:
  fixes news :: "'event"
    and determined locallyBlocked natural :: "'event \<Rightarrow> bool"
  assumes "\<forall> e. natural e \<longrightarrow> determined e"
    "\<not> determined news"
    "\<not> locallyBlocked news"
  shows "(\<not> natural news \<and> \<not> locallyBlocked news) \<and> \<not> (\<forall> e. \<not> natural e \<longrightarrow> locallyBlocked e)"
  using assms by blast

end
