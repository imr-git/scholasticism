theory The_Psalter_Gloss_And_The_Order_Of_Prophetic_Knowledge_Disputed
  imports Degrees_Of_Prophecy The_Mirror_The_Dreamer_The_Interpreter_And_The_Saying_Of_Caiaphas_Disputed
begin

datatype prophetic_reception = EcstasyR | VisionR | DreamR | CloudR | VoiceR | ParableR | FullnessR
datatype prophetic_faculty = SenseF | ImageF | IntellectF
fun faculty_of :: "prophetic_reception \<Rightarrow> prophetic_faculty" where
 "faculty_of EcstasyR=ImageF" | "faculty_of VisionR=ImageF" | "faculty_of DreamR=ImageF"
 | "faculty_of CloudR=SenseF" | "faculty_of VoiceR=SenseF" | "faculty_of ParableR=SenseF" | "faculty_of FullnessR=IntellectF"

lemma knowing_every_future_broadly_can_include_a_warning_without_making_it_foreknowledge_in_the_strict_sense:
  fixes broad asEvent inCauses :: "'m \<Rightarrow> bool"
    and threat :: "'m"
  assumes "\<forall> x. broad x \<longleftrightarrow> asEvent x \<or> inCauses x"
    "inCauses threat"
    "\<not> asEvent threat"
  shows "broad threat \<and> \<not> (\<forall> x. broad x \<longrightarrow> asEvent x)"
  using assms by blast

lemma jeremiahs_two_conditional_declarations_can_change_the_announced_outcome_in_opposite_directions:
 "\<exists>loss benefit :: bool \<Rightarrow> bool. (\<forall>p. p \<longrightarrow> loss p) \<and> (\<forall>f. f \<longrightarrow> benefit f) \<and> \<not>(\<forall>p. loss p) \<and> \<not>(\<forall>f. benefit f)"
 proof -
  obtain outcome :: "bool \<Rightarrow> bool" where e: "\<forall>x. x \<longrightarrow> outcome x" "\<not>(\<forall>x. outcome x)"
   using a_true_conditional_warning_need_not_be_an_unconditional_forecast by blast
  show ?thesis by (rule exI[where x=outcome], rule exI[where x=outcome], simp add: e)
 qed

lemma isidores_seven_modes_cover_three_faculties_without_distinguishing_every_mode_by_faculty:
 "(\<forall>f. \<exists>m. faculty_of m=f) \<and> (\<exists>a b. a\<noteq>b \<and> faculty_of a=faculty_of b)"
 proof
  show "\<forall>f. \<exists>m. faculty_of m = f"
   apply (intro allI) subgoal for f by (cases f; metis faculty_of.simps) done
  show "\<exists>a b. a\<noteq>b \<and> faculty_of a=faculty_of b"
   by (rule exI[where x=DreamR], rule exI[where x=EcstasyR], simp)
 qed

lemma attributing_the_matthew_gloss_to_jerome_does_not_equate_distinct_predicates_in_its_division:
  fixes predestined mixed humanChoice :: "'e \<Rightarrow> bool"
    and birth :: "'e"
  assumes "predestined birth \<and> \<not> humanChoice birth"
    "\<forall> e. mixed e \<longrightarrow> humanChoice e"
  shows "\<exists> e. predestined e \<and> \<not> mixed e"
  using assms by blast

lemma foreknowledge_in_the_broad_sense_does_not_collapse_the_distinction_of_event_and_causal_order:
  fixes broad inItself causal :: "'m \<Rightarrow> bool"
    and threat :: "'m"
  assumes "\<forall> x. broad x \<longleftrightarrow> inItself x \<or> causal x"
    "causal threat"
    "\<not> inItself threat"
  shows "broad threat \<and> \<not> (\<forall> x. broad x \<longrightarrow> inItself x)"
  by (rule knowing_every_future_broadly_can_include_a_warning_without_making_it_foreknowledge_in_the_strict_sense[where broad=broad and asEvent=inItself and inCauses=causal and threat=threat, OF assms])

lemma a_single_rule_of_conditional_truth_suffices_for_jeremiahs_threat_and_promise:
 "\<exists>loss benefit :: bool \<Rightarrow> bool. (\<forall>p. p \<longrightarrow> loss p) \<and> (\<forall>f. f \<longrightarrow> benefit f) \<and> \<not>(\<forall>p. loss p) \<and> \<not>(\<forall>f. benefit f)"
 by (rule jeremiahs_two_conditional_declarations_can_change_the_announced_outcome_in_opposite_directions)

lemma a_difference_of_receptive_mode_can_leave_the_faculty_unchanged:
 "\<exists>a b. a\<noteq>b \<and> faculty_of a=faculty_of b"
 by (rule conjunct2[OF isidores_seven_modes_cover_three_faculties_without_distinguishing_every_mode_by_faculty])

lemma receiving_and_interpreting_a_given_image_together_exceeds_possessing_either_qualification_alone:
  fixes sees interprets :: "'p \<Rightarrow> bool"
    and both dreamer interpreter :: "'p"
  assumes "sees both \<and> interprets both"
    "sees dreamer \<and> \<not> interprets dreamer"
    "interprets interpreter \<and> \<not> sees interpreter"
  shows "both \<noteq> dreamer \<and> both \<noteq> interpreter \<and> dreamer \<noteq> interpreter"
  using assms by metis

lemma reaching_more_patients_and_using_more_remedies_are_different_comparisons:
  fixes treats :: "'p \<Rightarrow> bool"
    and uses :: "'r \<Rightarrow> bool"
    and firstPatient otherPatient :: "'p"
    and firstMeans extraMeans :: "'r"
  assumes "firstPatient \<noteq> otherPatient \<and> treats firstPatient \<and> treats otherPatient"
    "uses firstMeans \<and> \<not> uses extraMeans"
  shows "(\<exists> p q. p \<noteq> q \<and> treats p \<and> treats q) \<and> (\<exists> r s. uses r \<and> \<not> uses s)"
  using assms by blast

lemma official_announcement_in_the_divine_person_and_intellectual_illumination_can_have_different_extensions:
  fixes inspired announcesByOffice :: "'p \<Rightarrow> bool"
    and writer prophet :: "'p"
  assumes "inspired writer \<and> \<not> announcesByOffice writer"
    "inspired prophet \<and> announcesByOffice prophet"
  shows "(\<exists> p. inspired p \<and> announcesByOffice p) \<and> \<not> (\<forall> p. inspired p \<longrightarrow> announcesByOffice p)"
  using assms by blast

lemma a_phantasm_from_ordinary_sense_does_not_entail_a_new_vision_given_for_this_revelation:
  fixes understands usesImage hasNewVision :: "'e \<Rightarrow> bool"
    and instanceOfLight :: "'e"
  assumes "understands instanceOfLight"
    "\<forall> e. understands e \<longrightarrow> usesImage e"
    "\<not> hasNewVision instanceOfLight"
  shows "usesImage instanceOfLight \<and> \<not> (\<forall> e. understands e \<longrightarrow> hasNewVision e)"
  using assms by blast

lemma the_psalter_gloss_ranks_a_disclosure_without_fresh_exterior_aid_when_the_same_truth_is_manifested:
  fixes manifests :: "'m \<Rightarrow> 'p \<Rightarrow> bool"
    and clearer better :: "'m \<Rightarrow> 'm \<Rightarrow> bool"
    and david figure :: "'m"
    and truth :: "'p"
  assumes "manifests david truth"
    "manifests figure truth"
    "clearer david figure"
    "\<forall> a b c. manifests a c \<longrightarrow> manifests b c \<longrightarrow> clearer a b \<longrightarrow> better a b"
  shows "better david figure"
  by (rule when_the_truth_is_the_same_a_clearer_manifestation_better_attains_the_end[where manifests=manifests and clearer=clearer and betterForEnd=better and direct=david and figurative=figure and truth=truth, OF assms])

lemma augustines_comparison_between_a_dreamer_and_an_interpreter_presupposes_a_message_given_in_images:
  fixes sees understands :: "'p \<Rightarrow> bool"
    and full first last :: "'p"
  assumes "sees full \<and> understands full"
    "sees first \<and> \<not> understands first"
    "understands last \<and> \<not> sees last"
  shows "full \<noteq> first \<and> full \<noteq> last \<and> first \<noteq> last"
  by (rule receiving_and_interpreting_a_given_image_together_exceeds_possessing_either_qualification_alone[where sees=sees and interprets=understands and both=full and dreamer=first and interpreter=last, OF assms])

lemma the_number_of_people_who_reach_an_end_and_the_number_of_means_needed_for_one_person_must_be_counted_separately:
  fixes reaches :: "'p \<Rightarrow> bool"
    and needs :: "'r \<Rightarrow> bool"
    and p q :: "'p"
    and r s :: "'r"
  assumes "p \<noteq> q \<and> reaches p \<and> reaches q"
    "needs r \<and> \<not> needs s"
  shows "(\<exists> x y. x \<noteq> y \<and> reaches x \<and> reaches y) \<and> (\<exists> a b. needs a \<and> \<not> needs b)"
  by (rule reaching_more_patients_and_using_more_remedies_are_different_comparisons[where treats=reaches and uses=needs and firstPatient=p and otherPatient=q and firstMeans=r and extraMeans=s, OF assms])

lemma the_name_of_prophet_by_office_has_a_narrower_scope_than_divinely_aided_writing:
  fixes aided speaksByOffice :: "'p \<Rightarrow> bool"
    and writer prophet :: "'p"
  assumes "aided writer \<and> \<not> speaksByOffice writer"
    "aided prophet \<and> speaksByOffice prophet"
  shows "(\<exists> p. aided p \<and> speaksByOffice p) \<and> \<not> (\<forall> p. aided p \<longrightarrow> speaksByOffice p)"
  by (rule official_announcement_in_the_divine_person_and_intellectual_illumination_can_have_different_extensions[where inspired=aided and announcesByOffice=speaksByOffice and writer=writer and prophet=prophet, OF assms])

lemma using_familiar_images_in_present_life_is_compatible_with_intellectual_disclosure_without_a_new_vision:
  fixes understands usesImage newVision :: "'e \<Rightarrow> bool"
    and actOfKnowing :: "'e"
  assumes "understands actOfKnowing"
    "\<forall> e. understands e \<longrightarrow> usesImage e"
    "\<not> newVision actOfKnowing"
  shows "usesImage actOfKnowing \<and> \<not> (\<forall> e. understands e \<longrightarrow> newVision e)"
  by (rule a_phantasm_from_ordinary_sense_does_not_entail_a_new_vision_given_for_this_revelation[where understands=understands and usesImage=usesImage and hasNewVision=newVision and instanceOfLight=actOfKnowing, OF assms])

lemma signs_at_different_grades_can_supply_evidence_about_the_light_by_which_a_truth_is_judged:
  fixes signGrade :: "'e \<Rightarrow> 'g"
    and lightGrade :: "'e \<Rightarrow> 'h"
    and x y :: "'e"
  assumes "\<forall> a b. lightGrade a = lightGrade b \<longrightarrow> signGrade a = signGrade b"
    "signGrade x \<noteq> signGrade y"
  shows "lightGrade x \<noteq> lightGrade y"
  using assms by blast

lemma two_appearances_to_one_person_can_differ_in_grade_if_the_episode_is_the_unit_of_comparison:
  fixes recipient :: "'e \<Rightarrow> 'p"
    and grade :: "'e \<Rightarrow> 'g"
    and one another :: "'e"
  assumes "recipient one = recipient another"
    "grade one \<noteq> grade another"
  shows "\<not> (\<exists>personGrade :: 'p \<Rightarrow> 'g. \<forall> e. grade e = personGrade (recipient e))"
  using assms by metis

lemma a_difference_of_announcement_need_not_be_a_difference_in_what_was_received:
  fixes receivedContent :: "'a \<Rightarrow> 'r"
    and byWord :: "'a \<Rightarrow> bool"
    and utterance deed :: "'a"
  assumes "receivedContent utterance = receivedContent deed"
    "byWord utterance \<and> \<not> byWord deed"
  shows "utterance \<noteq> deed \<and> \<not> (\<forall> a b. receivedContent a = receivedContent b \<longrightarrow> (byWord a \<longleftrightarrow> byWord b))"
  using assms by metis

lemma knowing_that_a_thing_is_so_need_not_yet_be_knowing_its_explanatory_cause:
  fixes knowsFact knowsCause :: "'p \<Rightarrow> 'c \<Rightarrow> bool"
    and demonstrator observer :: "'p"
    and conclusion :: "'c"
  assumes "knowsFact demonstrator conclusion \<and> knowsCause demonstrator conclusion"
    "knowsFact observer conclusion \<and> \<not> knowsCause observer conclusion"
  shows "(\<exists> p. knowsFact p conclusion \<and> knowsCause p conclusion) \<and> \<not> (\<forall> p. knowsFact p conclusion \<longrightarrow> knowsCause p conclusion)"
  using assms by blast

lemma the_inference_from_a_difference_of_signs_to_interior_light_requires_the_signs_to_track_that_light:
  fixes mark :: "'e \<Rightarrow> 'g"
    and light :: "'e \<Rightarrow> 'h"
    and x y :: "'e"
  assumes "\<forall> a b. light a = light b \<longrightarrow> mark a = mark b"
    "mark x \<noteq> mark y"
  shows "light x \<noteq> light y"
  by (rule signs_at_different_grades_can_supply_evidence_about_the_light_by_which_a_truth_is_judged[where signGrade=mark and lightGrade=light and x=x and y=y, OF assms])

lemma successive_grades_in_one_prophet_do_not_define_a_single_personal_grade:
  fixes person :: "'e \<Rightarrow> 'p"
    and rankOf :: "'e \<Rightarrow> 'g"
    and earlier later :: "'e"
  assumes "person earlier = person later"
    "rankOf earlier \<noteq> rankOf later"
  shows "\<not> (\<exists>f :: 'p \<Rightarrow> 'g. \<forall> e. rankOf e = f (person e))"
  by (rule two_appearances_to_one_person_can_differ_in_grade_if_the_episode_is_the_unit_of_comparison[where recipient=person and grade=rankOf and one=earlier and another=later, OF assms])

lemma adapting_an_announcement_to_its_audience_can_preserve_the_revealed_content:
  fixes content :: "'a \<Rightarrow> 'c"
    and linguistic :: "'a \<Rightarrow> bool"
    and speech deed :: "'a"
  assumes "content speech = content deed"
    "linguistic speech \<and> \<not> linguistic deed"
  shows "speech \<noteq> deed \<and> \<not> (\<forall> a b. content a = content b \<longrightarrow> (linguistic a \<longleftrightarrow> linguistic b))"
  by (rule a_difference_of_announcement_need_not_be_a_difference_in_what_was_received[where receivedContent=content and byWord=linguistic and utterance=speech and deed=deed, OF assms])

end
