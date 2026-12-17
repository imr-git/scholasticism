theory Wisdoms_Addressee_And_The_Two_Directions_Of_Studiousness_Disputed
  imports Study_And_Desire_To_Know The_Freedom_To_Resist_The_Instrument_And_The_Moral_Sense_Of_Genesis_Disputed
begin

lemma attention_required_for_every_work_can_have_knowledge_as_its_immediate_term:
  fixes studiesFor guides :: "'k \<Rightarrow> 'a \<Rightarrow> bool"
    and inquiry :: "'k"
    and task :: "'a"
  assumes "studiesFor inquiry task"
    "\<forall> k a. studiesFor k a \<longrightarrow> guides k a"
  shows "\<exists> k. studiesFor k task \<and> guides k task"
  by (rule practical_study_immediately_seeks_the_knowledge_that_guides_an_act[where studiesFor=studiesFor and directs=guides and inquiry=inquiry and work=task, OF assms])

lemma a_care_which_has_bodily_adornment_for_its_remote_end_can_involve_inquiry_about_achieving_it:
  fixes bodily :: "'g \<Rightarrow> bool"
    and asksHow :: "'k \<Rightarrow> 'g \<Rightarrow> bool"
    and apparel :: "'g"
    and inquiry :: "'k"
  assumes "bodily apparel"
    "asksHow inquiry apparel"
  shows "\<exists> k g. bodily g \<and> asksHow k g"
  using assms by blast

lemma jeremiahs_use_of_study_for_gain_can_name_the_end_of_an_earthly_expertise:
  fixes studiesFor directs :: "'k \<Rightarrow> 'a \<Rightarrow> bool"
    and expertise :: "'k"
    and gain :: "'a"
  assumes "studiesFor expertise gain"
    "\<forall> k a. studiesFor k a \<longrightarrow> directs k a"
  shows "\<exists> k. studiesFor k gain \<and> directs k gain"
  by (rule practical_study_immediately_seeks_the_knowledge_that_guides_an_act[where studiesFor=studiesFor and directs=directs and inquiry=expertise and work=gain, OF assms])

datatype wisdom_wording = AquinasWording | NovaVulgataWording
datatype wisdom_speaker = ParentSpeaking | SonAddressed
definition wisdom_recipient :: "wisdom_wording \<Rightarrow> wisdom_speaker" where
 "wisdom_recipient w = SonAddressed"
fun wisdom_respondent where
  "wisdom_respondent AquinasWording = SonAddressed"
| "wisdom_respondent NovaVulgataWording = ParentSpeaking"
lemma the_two_wordings_of_proverbs_share_the_recipient_of_the_counsel_but_assign_the_response_to_different_speakers:
 "wisdom_recipient AquinasWording = wisdom_recipient NovaVulgataWording \<and>
  wisdom_respondent AquinasWording \<noteq> wisdom_respondent NovaVulgataWording"
 by (simp add: wisdom_recipient_def)

lemma the_prior_rational_direction_of_a_practical_task_explains_why_knowledge_is_primary_in_its_study:
  fixes rationalDirection :: "'k \<Rightarrow> 'a \<Rightarrow> bool"
    and rightWork :: "'a \<Rightarrow> bool"
    and task :: "'a"
  assumes "rightWork task"
    "\<forall> a. rightWork a \<longrightarrow> (\<exists> k. rationalDirection k a)"
  shows "\<exists> k. rationalDirection k task"
  using assms by blast

lemma matthews_relation_of_treasure_and_heart_explains_attention_through_the_end_to_which_someone_is_attached:
  fixes attached inquiresHow :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and bodily :: "'g \<Rightarrow> bool"
    and person :: "'p"
    and comfort :: "'g"
  assumes "attached person comfort"
    "bodily comfort"
    "\<forall> p g. attached p g \<longrightarrow> inquiresHow p g"
  shows "\<exists> p g. bodily g \<and> attached p g \<and> inquiresHow p g"
  using assms by blast

lemma the_knowledge_acquired_for_gain_can_be_real_while_its_purpose_is_acquisitive:
  fixes sought :: "'g \<Rightarrow> bool"
    and orderedTo :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
    and expertise wealth :: "'g"
  assumes "sought expertise"
    "sought wealth"
    "orderedTo expertise wealth"
    "expertise \<noteq> wealth"
  shows "\<exists> x y. sought x \<and> sought y \<and> orderedTo x y \<and> x \<noteq> y"
  using assms by blast

lemma a_general_term_for_a_virtuous_person_does_not_make_every_virtue_an_instance_of_this_special_mode_of_restraint:
  fixes earnest regulatesStudy :: "'a \<Rightarrow> bool"
    and sensibleChoice :: "'a"
  assumes "earnest sensibleChoice"
    "\<not> regulatesStudy sensibleChoice"
  shows "\<not> (\<forall> a. earnest a \<longrightarrow> regulatesStudy a)"
  using assms by blast

lemma judging_a_truth_and_willing_to_inquire_are_separately_measurable_acts:
  fixes appropriateDesire knows :: "'p \<Rightarrow> 's \<Rightarrow> bool"
    and learner :: "'p"
    and subjectMatter :: "'s"
  assumes "appropriateDesire learner subjectMatter"
    "\<not> knows learner subjectMatter"
  shows "\<not> (\<forall> p s. appropriateDesire p s \<longrightarrow> knows p s)"
  by (rule the_desire_to_know_and_the_truth_of_what_is_known_can_be_measured_separately[where orderlyDesire=appropriateDesire and knows=knows and learner=learner and subjectMatter=subjectMatter, OF assms])

lemma the_name_taken_from_assiduous_application_does_not_exclude_an_upper_measure_on_the_same_pursuit:
  fixes requiresEffort restrainsScope :: "'a \<Rightarrow> bool"
    and study :: "'a"
  assumes "requiresEffort study"
    "restrainsScope study"
  shows "\<not> (\<forall> a. requiresEffort a \<longrightarrow> \<not> restrainsScope a)"
  using assms by blast

lemma augustines_restraint_of_curiosity_can_ground_an_alliance_with_temperance_under_its_mode_of_regulation:
  fixes measuresKnowledge measuresAppetite allied :: "'v \<Rightarrow> bool"
    and studiousness :: "'v"
  assumes "measuresKnowledge studiousness"
    "\<forall> v. measuresKnowledge v \<longrightarrow> measuresAppetite v"
    "\<forall> v. measuresAppetite v \<longrightarrow> allied v"
  shows "allied studiousness"
  by (rule studiousness_shares_temperances_mode_of_governing_an_appetite[where measuresDesireForKnowledge=measuresKnowledge and measuresNaturalAppetite=measuresAppetite and alliedToTemperance=allied and studiousness=studiousness, OF assms])

lemma prudences_role_in_every_moral_virtue_can_extend_a_name_based_on_reasoned_care:
  fixes moral requiresPrudence underBroadName :: "'v \<Rightarrow> bool"
  assumes "\<forall> v. moral v \<longrightarrow> requiresPrudence v"
    "\<forall> v. requiresPrudence v \<longrightarrow> underBroadName v"
  shows "\<forall> v. moral v \<longrightarrow> underBroadName v"
  using assms by blast

lemma an_intellectually_successful_inquiry_can_still_need_a_moral_appraisal_of_why_it_was_undertaken:
  fixes trueResult improperAim ordered :: "'a \<Rightarrow> bool"
    and inquiry :: "'a"
  assumes "trueResult inquiry"
    "improperAim inquiry"
    "\<forall> a. improperAim a \<longrightarrow> \<not> ordered a"
  shows "\<exists> a. trueResult a \<and> \<not> ordered a"
  using assms by blast

lemma the_same_study_may_require_steadiness_against_fatigue_and_restraint_against_excessive_curiosity:
  fixes countersFatigue restrainsExcess :: "'a \<Rightarrow> bool"
    and disciplined :: "'a"
  assumes "countersFatigue disciplined"
    "restrainsExcess disciplined"
  shows "\<exists> a. countersFatigue a \<and> restrainsExcess a"
  using assms by blast

end
