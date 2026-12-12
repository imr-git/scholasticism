theory The_Last_Instant_And_The_Grammar_Of_Conversion
  imports Appearances_The_Object_Of_Sight_And_The_Substantial_Form
begin

lemma the_two_endpoint_objection_requires_there_to_be_a_last_bread_instant_as_well_as_a_first_body_instant:
  fixes lastBread firstBody :: "'t"
    and earlier :: "'t \<Rightarrow> 't \<Rightarrow> bool"
  assumes "earlier lastBread firstBody"
    "\<forall> x y. earlier x y \<longrightarrow> (\<exists> z. earlier x z \<and> earlier z y)"
  shows "\<exists> z. earlier lastBread z \<and> earlier z firstBody"
  using assms by blast

lemma a_dense_order_can_have_a_first_instant_of_the_body_without_a_last_instant_of_bread:
  fixes endTime :: "'t"
    and earlier :: "'t \<Rightarrow> 't \<Rightarrow> bool"
    and bread body :: "'t \<Rightarrow> bool"
  assumes "body endTime"
    "\<not> earlier endTime endTime"
    "\<forall> t. bread t \<longleftrightarrow> earlier t endTime"
    "\<forall> x y. earlier x y \<longrightarrow> (\<exists> z. earlier x z \<and> earlier z y)"
  shows "(body endTime \<and> \<not> bread endTime) \<and> \<not> (\<exists> last. bread last \<and> (\<forall> t. bread t \<longrightarrow> \<not> earlier last t))"
  using assms by blast

lemma assigning_nonexistence_to_every_instance_of_becoming_would_separate_becoming_from_completion:
  fixes beingMade completed existsAt :: "'t \<Rightarrow> bool"
  assumes "\<forall> t. beingMade t \<longrightarrow> \<not> existsAt t"
    "\<forall> t. completed t \<longrightarrow> existsAt t"
  shows "\<forall> t. beingMade t \<longrightarrow> \<not> completed t"
  using assms by blast

lemma the_present_result_and_an_earlier_absence_can_support_becoming_and_having_been_made_at_one_endpoint:
  fixes now before :: "'t"
    and earlier :: "'t \<Rightarrow> 't \<Rightarrow> bool"
    and existsAt :: "'t \<Rightarrow> bool"
  assumes "earlier before now"
    "\<not> existsAt before"
    "existsAt now"
  shows "existsAt now \<and> (\<exists> t. earlier t now \<and> \<not> existsAt t) \<and> before \<noteq> now"
  using assms by metis

lemma the_duration_of_the_utterance_would_transfer_to_its_effect_if_every_part_of_the_speech_effected_a_corresponding_part:
  fixes utterance :: "'e"
    and spokenSuccessively effectsSuccessively :: "'e \<Rightarrow> bool"
  assumes "spokenSuccessively utterance"
    "\<forall> e. spokenSuccessively e \<longrightarrow> effectsSuccessively e"
  shows "effectsSuccessively utterance"
  using assms by blast

lemma a_successively_spoken_form_can_acquire_its_efficacy_only_at_the_completion_of_its_meaning:
  fixes early finalPoint :: "'t"
    and meaningComplete effective :: "'t \<Rightarrow> bool"
  assumes "\<not> meaningComplete early"
    "meaningComplete finalPoint"
    "\<forall> t. effective t \<longleftrightarrow> meaningComplete t"
  shows "(\<not> effective early \<and> effective finalPoint) \<and> early \<noteq> finalPoint"
  using assms by metis

lemma the_power_to_act_at_once_excludes_the_objection_that_the_agent_must_take_time:
  fixes god :: "'a"
    and infinitePower canActAtOnce mustTakeTime :: "'a \<Rightarrow> bool"
  assumes "infinitePower god"
    "\<forall> a. infinitePower a \<longrightarrow> canActAtOnce a"
    "\<forall> a. mustTakeTime a \<longrightarrow> \<not> canActAtOnce a"
  shows "canActAtOnce god \<and> \<not> mustTakeTime god"
  using assms by blast

lemma degree_of_form_preparation_of_subject_and_need_of_agent_are_three_different_grounds_of_delay:
  fixes change :: "'e"
    and delay degrees preparation commonSubject agentNeedsTime :: "'e \<Rightarrow> bool"
  assumes "\<forall> e. delay e \<longrightarrow> degrees e \<or> preparation e \<or> agentNeedsTime e"
    "\<not> degrees change"
    "\<not> commonSubject change"
    "\<forall> e. preparation e \<longrightarrow> commonSubject e"
    "\<not> agentNeedsTime change"
  shows "\<not> delay change"
proof -
  have prep: "\<not> preparation change" by (rule a_successive_preparation_would_require_a_persisting_subject_of_preparation[where conversion=change and progressivePreparation=preparation and commonSubject=commonSubject, OF assms(3,4)])
  from assms(1,2,5) prep show ?thesis by blast
qed

lemma the_inference_from_made_from_to_a_persisting_subject_requires_the_same_grammar_for_every_use_of_from:
  fixes bread :: "'e"
    and startingTerm persistingSubject :: "'e \<Rightarrow> bool"
  assumes "\<forall> x. startingTerm x \<longrightarrow> persistingSubject x"
    "\<not> persistingSubject bread"
  shows "\<not> startingTerm bread"
  using assms by blast

lemma morning_can_name_the_earlier_term_of_day_without_naming_a_subject_that_itself_becomes_day:
  fixes morning day :: "'t"
    and earlier subjectBecomes :: "'t \<Rightarrow> 't \<Rightarrow> bool"
  assumes "earlier morning day"
    "\<not> subjectBecomes morning day"
  shows "(earlier morning day \<and> \<not> subjectBecomes morning day) \<and> \<not> (\<forall> x y. earlier x y \<longrightarrow> subjectBecomes x y)"
  using assms by blast

lemma the_argument_from_becoming_to_is_requires_a_continuing_subject_of_the_later_predicate:
  fixes altar :: "'c"
    and converted everIdentical :: "'c \<Rightarrow> bool"
  assumes "\<not> everIdentical altar"
    "\<forall> c. converted c \<longrightarrow> everIdentical c"
  shows "\<not> converted altar"
  using assms by blast

lemma a_demonstrative_tracking_the_gift_across_the_change_does_not_predicate_the_body_of_still_existing_bread:
  fixes gift :: "'g"
    and before after :: "'t"
    and bread body :: "'g \<Rightarrow> 't \<Rightarrow> bool"
  assumes "bread gift before"
    "body gift after"
    "\<not> bread gift after"
  shows "(\<exists> x. bread x before \<and> body x after) \<and> \<not> (\<forall> x. body x after \<longrightarrow> bread x after) \<and> before \<noteq> after"
  by (rule what_was_bread_can_be_called_the_body_after_conversion_without_predicating_body_of_remaining_bread[where gift=gift and before=before and after=after and isBread=bread and isBody=body, OF assms(1-3)])

lemma an_argument_from_greater_difficulty_requires_a_rule_transferring_the_grammar_of_creation_to_conversion:
  fixes creation change :: "'e"
    and harder :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and conversionTerm :: "'e \<Rightarrow> bool"
  assumes "harder change creation"
    "\<not> conversionTerm creation"
    "\<forall> x y. harder x y \<longrightarrow> conversionTerm x \<longrightarrow> conversionTerm y"
  shows "\<not> conversionTerm change"
  using assms by blast

lemma an_existent_starting_term_can_ground_the_word_conversion_even_if_another_divine_work_starts_from_nothing:
  fixes creation rite :: "'e"
    and positiveSource orderOfTerms passesInto :: "'e \<Rightarrow> bool"
  assumes "orderOfTerms creation \<and> orderOfTerms rite"
    "\<not> positiveSource creation"
    "passesInto rite"
    "\<forall> e. passesInto e \<longrightarrow> positiveSource e"
  shows "(orderOfTerms creation \<and> orderOfTerms rite) \<and> (passesInto rite \<and> \<not> passesInto creation)"
  using assms by blast

lemma requiring_passive_potency_in_every_source_of_change_would_exclude_making_the_body_from_bread:
  fixes rite :: "'e"
    and passivePotency conversion :: "'e \<Rightarrow> bool"
  assumes "\<not> passivePotency rite"
    "\<forall> e. conversion e \<longrightarrow> passivePotency e"
  shows "\<not> conversion rite"
  using assms by blast

lemma creative_active_power_can_account_for_a_change_in_the_absence_of_a_receptive_subject_with_a_passive_potency:
  fixes rite :: "'e"
    and activePower commonSubject passivePotency :: "'e \<Rightarrow> bool"
  assumes "activePower rite"
    "\<not> commonSubject rite"
    "\<forall> e. passivePotency e \<longrightarrow> commonSubject e"
  shows "(activePower rite \<and> \<not> passivePotency rite) \<and> \<not> (\<forall> e. activePower e \<longrightarrow> passivePotency e)"
  using assms by blast

lemma ambroses_temporal_qualification_locates_the_body_after_the_consecration_while_preserving_the_earlier_designation:
  fixes before after :: "'t"
    and consecrated bodyCalled :: "'t \<Rightarrow> bool"
  assumes "\<not> consecrated before"
    "consecrated after"
    "\<forall> t. bodyCalled t \<longleftrightarrow> consecrated t"
  shows "\<not> bodyCalled before \<and> bodyCalled after"
  using assms by blast

lemma creation_natural_change_and_eucharistic_conversion_share_an_order_without_sharing_the_same_continuing_subject_or_positive_source:
  fixes creation natural conversion :: "'e"
    and ordered commonSubject positiveSource :: "'e \<Rightarrow> bool"
  assumes "ordered creation \<and> ordered natural \<and> ordered conversion"
    "\<not> commonSubject creation \<and> \<not> positiveSource creation"
    "commonSubject natural \<and> positiveSource natural"
    "\<not> commonSubject conversion \<and> positiveSource conversion"
  shows "(ordered creation \<and> ordered natural \<and> ordered conversion) \<and> creation \<noteq> conversion \<and> natural \<noteq> conversion \<and> creation \<noteq> natural"
  using assms by metis

end
