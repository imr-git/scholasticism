theory Aquinas_ProperSensiblesAndFallibleDefinitions
  imports Aquinas_TheActorTheDiagonalAndTheBentOar
begin

lemma accurate_reporting_of_the_sensory_affection_excludes_error_about_the_affection_itself:
  fixes throughWater :: "'kind"
    and affection reported :: "'kind \<Rightarrow> 'kind"
    and correctAboutAffection :: "'kind \<Rightarrow> bool"
  assumes "reported throughWater = affection throughWater"
    "\<forall> s. reported s = affection s \<longrightarrow> correctAboutAffection s"
  shows "correctAboutAffection throughWater"
  using assms by auto

lemma a_restriction_to_proper_sensation_leaves_open_error_on_an_imaginative_presentation:
  fixes percept imagined :: "'kind"
    and properSensation imagination reliable :: "'kind \<Rightarrow> bool"
  assumes "properSensation percept \<and> imagination imagined \<and> \<not> properSensation imagined"
    "\<forall> x. properSensation x \<longrightarrow> reliable x"
  shows "reliable percept \<and> (\<exists> x. imagination x \<and> \<not> properSensation x)"
  using assms by auto

lemma falsity_restricted_to_recognized_propositional_assessment_would_be_absent_from_bare_sensation:
  fixes percept :: "'kind"
    and makesPredication falseAsJudgment :: "'kind \<Rightarrow> bool"
  assumes "\<not> makesPredication percept"
    "\<forall> x. falseAsJudgment x \<longrightarrow> makesPredication x"
  shows "\<not> falseAsJudgment percept"
  using assms by auto

lemma a_resembling_sound_or_visible_object_can_be_taken_for_an_absent_original:
  fixes appearance original :: "'kind"
    and resembles :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and identifiedAs :: "'kind \<Rightarrow> 'kind"
    and originalPresent :: "'kind \<Rightarrow> bool"
  assumes "resembles appearance original \<and> identifiedAs appearance = original"
    "\<not> originalPresent original"
  shows "resembles appearance original \<and> \<not> originalPresent (identifiedAs appearance)"
  using assms by auto

lemma error_about_a_proper_sensible_requires_a_failure_of_the_ordinary_conditions_of_reception:
  fixes taste :: "'kind"
    and proper healthy faithful errorState :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. proper x \<longrightarrow> healthy x \<longrightarrow> faithful x"
    "\<forall> x. errorState x \<longrightarrow> \<not> faithful x"
    "proper taste \<and> errorState taste"
  shows "\<not> healthy taste"
  using sensory_error_and_the_proper_object[where proper=proper and healthy=healthy and faithful=faithful and error=errorState, OF assms(1,2)] assms(3) by blast

lemma a_healthy_sense_can_be_accurate_about_color_and_mistaken_about_its_colored_bearer:
  fixes seenObject :: "'person"
    and actualColor estimatedColor actualIdentity estimatedIdentity :: "'person \<Rightarrow> 'kind"
    and healthy :: "bool"
  assumes "healthy"
    "estimatedColor seenObject = actualColor seenObject"
    "estimatedIdentity seenObject \<noteq> actualIdentity seenObject"
  shows "healthy \<and> estimatedColor seenObject = actualColor seenObject \<and> \<not> (\<forall> x. estimatedColor x = actualColor x \<longrightarrow> estimatedIdentity x = actualIdentity x)"
  using assms by auto

lemma the_bent_oar_distinguishes_a_correct_report_of_an_experience_from_an_incorrect_report_of_an_object:
  fixes imageReport affection oarShape :: "'kind"
  assumes "imageReport = affection"
    "affection \<noteq> oarShape"
  shows "imageReport = affection \<and> imageReport \<noteq> oarShape"
  using assms by auto

lemma an_image_retained_in_absence_cannot_by_itself_establish_the_presence_of_its_original:
  fixes dreamedPerson :: "'kind"
    and imagined present :: "'kind \<Rightarrow> bool"
  assumes "imagined dreamedPerson \<and> \<not> present dreamedPerson"
  shows "\<not> (\<forall> x. imagined x \<longrightarrow> present x)"
  using assms by auto

lemma a_discrepant_sensory_apprehension_can_lack_reflexive_recognition_of_its_own_error:
  fixes percept :: "'kind"
    and compares recognizesError :: "'kind \<Rightarrow> bool"
    and represented actual :: "'kind \<Rightarrow> 'kind"
  assumes "represented percept \<noteq> actual percept"
    "\<not> compares percept"
    "\<forall> x. recognizesError x \<longrightarrow> compares x"
  shows "represented percept \<noteq> actual percept \<and> \<not> recognizesError percept"
  using assms by auto

lemma augustines_denial_of_understanding_concerns_the_very_point_on_which_a_person_is_mistaken:
  fixes mistakenPoint otherPoint :: "'kind"
    and errsOn understands :: "'kind \<Rightarrow> bool"
  assumes "errsOn mistakenPoint"
    "\<forall> f. errsOn f \<longrightarrow> \<not> understands f"
    "understands otherPoint"
  shows "\<not> understands mistakenPoint \<and> understands otherPoint \<and> mistakenPoint \<noteq> otherPoint"
  using assms by auto

lemma unrestricted_infallibility_follows_only_if_every_intellectual_operation_counts_as_intellect_in_the_restricted_sense:
  fixes act :: "'kind"
    and intellectual immediate right :: "'kind \<Rightarrow> bool"
  assumes "intellectual act"
    "\<forall> x. intellectual x \<longrightarrow> immediate x"
    "\<forall> x. immediate x \<longrightarrow> right x"
  shows "right act"
  using assms by auto

lemma combination_in_a_thinking_subject_allows_a_false_predication_about_an_understood_thing:
  fixes subjectItem :: "'person"
    and feature :: "'kind"
    and attributed holds falsePredication :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "attributed subjectItem feature"
    "\<not> holds subjectItem feature"
    "\<forall> x f. attributed x f \<longrightarrow> \<not> holds x f \<longrightarrow> falsePredication x f"
  shows "falsePredication subjectItem feature"
  using assms by auto

lemma a_true_grasp_of_what_a_thing_is_does_not_secure_every_subsequent_predication:
  fixes person :: "'person"
    and feature :: "'kind"
    and grasped :: "'person \<Rightarrow> bool"
    and attributed holds falsePredication :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "grasped person"
    "attributed person feature"
    "\<not> holds person feature"
    "\<forall> x f. attributed x f \<longrightarrow> \<not> holds x f \<longrightarrow> falsePredication x f"
  shows "grasped person \<and> falsePredication person feature"
  using false_composition_can_follow_simple_apprehension[where thing=person and feature=feature and grasped=grasped and attributed=attributed and holds=holds and falseJudgment=falsePredication, OF assms] .

lemma a_coherent_definition_can_be_wrongly_applied_while_an_inconsistent_definition_has_no_instance:
  fixes circle human :: "'kind"
    and circular rational quadruped :: "'kind \<Rightarrow> bool"
  assumes "circular circle \<and> \<not> circular human"
    "\<forall> x. rational x \<longrightarrow> \<not> quadruped x"
  shows "(\<exists> x. circular x) \<and> \<not> circular human \<and> \<not> (\<exists> x. rational x \<and> quadruped x)"
  using assms by auto

lemma a_demonstrated_conclusion_and_an_undemonstrated_error_can_occur_in_the_same_intellect:
  fixes demonstratedClaim mistakenClaim :: "'kind"
    and demonstrates believes trueClaim :: "'kind \<Rightarrow> bool"
  assumes "demonstrates demonstratedClaim"
    "\<forall> x. demonstrates x \<longrightarrow> trueClaim x"
    "believes mistakenClaim \<and> \<not> trueClaim mistakenClaim"
  shows "trueClaim demonstratedClaim \<and> \<not> demonstrates mistakenClaim \<and> \<not> (\<forall> x. believes x \<longrightarrow> trueClaim x)"
  using assms by auto

lemma understanding_the_terms_of_a_per_se_principle_discloses_the_predicate_contained_in_the_subjects_account:
  fixes subjectItem :: "'person"
    and feature :: "'kind"
    and fitsDefinition :: "'person \<Rightarrow> bool"
    and included :: "'kind \<Rightarrow> bool"
    and holds :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "fitsDefinition subjectItem"
    "included feature"
    "\<forall> x f. fitsDefinition x \<longrightarrow> included f \<longrightarrow> holds x f"
  shows "holds subjectItem feature"
  using assms by auto

end
