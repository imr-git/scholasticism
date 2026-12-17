theory The_Prophets_Community_Conditional_Warnings_And_The_Scope_Of_Necessity_Disputed
  imports Aquinas_ThePresenceOfContingentEvents The_Seer_The_Witness_Of_Sirach_And_The_Passing_Illumination_Disputed
begin

datatype prophetic_recipient = First_Recipient | Second_Recipient
datatype prophetic_subject = Present_Matter | Future_Matter

fun prophetic_teaching where
 "prophetic_teaching First_Recipient Present_Matter = True"
| "prophetic_teaching Second_Recipient Future_Matter = True"
| "prophetic_teaching _ _ = False"

lemma amos_can_be_read_as_addressing_the_community_of_prophets_without_assigning_every_message_to_every_prophet:
 "(\<forall>m. \<exists>p. prophetic_teaching p m) \<and> \<not>(\<exists>p. \<forall>m. prophetic_teaching p m)"
proof
 show "\<forall>m. \<exists>p. prophetic_teaching p m" by (metis prophetic_teaching.simps(1,2) prophetic_subject.exhaust)
 show "\<not>(\<exists>p. \<forall>m. prophetic_teaching p m)" by (metis prophetic_teaching.simps(3,4) prophetic_recipient.exhaust)
qed

lemma perfection_relative_to_the_end_of_a_disclosure_does_not_mean_completeness_with_respect_to_every_revealable_truth:
  fixes needed taught revealable :: "'c \<Rightarrow> bool"
    and other :: "'c"
  assumes "\<forall> c. needed c \<longrightarrow> taught c"
    "revealable other \<and> \<not> taught other"
  shows "(\<forall> c. needed c \<longrightarrow> taught c) \<and> \<not> needed other \<and> \<not> (\<forall> c. revealable c \<longrightarrow> taught c)"
  using assms by blast

lemma the_grammarians_command_of_a_discipline_presupposes_access_to_its_principles:
  fixes knownBySource disclosed received :: "'c \<Rightarrow> bool"
    and one other :: "'c"
  assumes "disclosed one"
    "\<not> disclosed other"
    "knownBySource other"
    "\<forall> c. received c \<longleftrightarrow> disclosed c"
  shows "received one \<and> \<not> (\<forall> c. knownBySource c \<longrightarrow> received c)"
  by (rule receiving_one_disclosure_does_not_give_all_the_contents_of_its_source[where knownToTeacher=knownBySource and disclosed=disclosed and knownFromRevelation=received and one=one and another=other, OF assms])

lemma gregorys_contrast_between_present_and_future_disclosures_supplies_revealable_subjects_one_recipient_can_lack:
  fixes knownBySource disclosed received :: "'c \<Rightarrow> bool"
    and present future :: "'c"
  assumes "disclosed present"
    "\<not> disclosed future"
    "knownBySource future"
    "\<forall> c. received c \<longleftrightarrow> disclosed c"
  shows "received present \<and> \<not> (\<forall> c. knownBySource c \<longrightarrow> received c)"
  by (rule the_grammarians_command_of_a_discipline_presupposes_access_to_its_principles[where knownBySource=knownBySource and disclosed=disclosed and received=received and one=present and other=future, OF assms])

lemma necessary_instruction_can_reach_the_people_through_their_prophets_collectively_with_no_omniscient_individual:
 "(\<forall>m. \<exists>p. prophetic_teaching p m) \<and> (\<forall>p. \<not>(\<forall>m. prophetic_teaching p m))"
 using amos_can_be_read_as_addressing_the_community_of_prophets_without_assigning_every_message_to_every_prophet by blast

lemma pauls_partial_prophecy_can_be_complete_for_its_office_while_remaining_incomplete_beside_the_final_vision:
  fixes requiredForOffice taught revealable :: "'c \<Rightarrow> bool"
    and other :: "'c"
  assumes "\<forall> c. requiredForOffice c \<longrightarrow> taught c"
    "revealable other \<and> \<not> taught other"
  shows "(\<forall> c. requiredForOffice c \<longrightarrow> taught c) \<and> \<not> requiredForOffice other \<and> \<not> (\<forall> c. revealable c \<longrightarrow> taught c)"
  by (rule perfection_relative_to_the_end_of_a_disclosure_does_not_mean_completeness_with_respect_to_every_revealable_truth[where needed=requiredForOffice and taught=taught and revealable=revealable and other=other, OF assms])

lemma a_prophets_receiving_a_particular_disclosure_leaves_unestablished_the_complete_command_of_principles_used_in_the_science_analogy:
  fixes knownBySource disclosed received :: "'c \<Rightarrow> bool"
    and particular other :: "'c"
  assumes "disclosed particular"
    "\<not> disclosed other"
    "knownBySource other"
    "\<forall> c. received c \<longleftrightarrow> disclosed c"
  shows "received particular \<and> \<not> (\<forall> c. knownBySource c \<longrightarrow> received c)"
  by (rule the_grammarians_command_of_a_discipline_presupposes_access_to_its_principles[where knownBySource=knownBySource and disclosed=disclosed and received=received and one=particular and other=other, OF assms])

lemma monicas_ability_to_distinguish_a_revelation_from_a_dream_in_an_instance_does_not_settle_every_prompting:
  fixes explicit knowsOrigin impulse :: "'e \<Rightarrow> bool"
    and message movement :: "'e"
  assumes "explicit message"
    "\<forall> e. explicit e \<longrightarrow> knowsOrigin e"
    "impulse movement"
    "\<not> knowsOrigin movement"
  shows "knowsOrigin message \<and> \<not> (\<forall> e. impulse e \<longrightarrow> knowsOrigin e)"
  by (rule certainty_about_explicit_revelation_need_not_extend_to_every_impulse[where explicit=explicit and knowsOrigin=knowsOrigin and impulse=impulse and message=message and movement=movement, OF assms])

lemma jeremiahs_charge_to_report_a_dream_as_a_dream_has_a_determinate_object_without_covering_every_unrecognized_impulse:
  fixes expresslyGiven reportable :: "'e \<Rightarrow> bool"
    and prompt :: "'e"
  assumes "\<forall> e. expresslyGiven e \<longrightarrow> reportable e"
    "\<not> reportable prompt"
  shows "\<not> expresslyGiven prompt \<and> \<not> (\<forall> e. expresslyGiven e)"
  using assms by blast

lemma greater_certainty_about_an_explicit_divine_disclosure_does_not_identify_every_thought_as_one:
  fixes explicit knowsOrigin impulse :: "'e \<Rightarrow> bool"
    and message movement :: "'e"
  assumes "explicit message"
    "\<forall> e. explicit e \<longrightarrow> knowsOrigin e"
    "impulse movement"
    "\<not> knowsOrigin movement"
  shows "knowsOrigin message \<and> \<not> (\<forall> e. impulse e \<longrightarrow> knowsOrigin e)"
  by (rule monicas_ability_to_distinguish_a_revelation_from_a_dream_in_an_instance_does_not_settle_every_prompting[where explicit=explicit and knowsOrigin=knowsOrigin and impulse=impulse and message=message and movement=movement, OF assms])

lemma gregorys_consulted_prophet_can_first_ascribe_his_own_judgment_to_inspiration_and_then_correct_it:
  fixes takesAsInspired corrects :: "'t \<Rightarrow> bool"
    and early later :: "'t"
  assumes "takesAsInspired early \<and> \<not> corrects early"
    "corrects later"
  shows "early \<noteq> later \<and> (\<exists> t. takesAsInspired t \<and> \<not> corrects t)"
  using assms by metis

lemma the_collected_reply_restricts_the_opening_arguments_to_what_is_expressly_revealed:
  fixes explicit knowsOrigin impulse :: "'e \<Rightarrow> bool"
    and message movement :: "'e"
  assumes "explicit message"
    "\<forall> e. explicit e \<longrightarrow> knowsOrigin e"
    "impulse movement"
    "\<not> knowsOrigin movement"
  shows "knowsOrigin message \<and> \<not> (\<forall> e. impulse e \<longrightarrow> knowsOrigin e)"
  by (rule monicas_ability_to_distinguish_a_revelation_from_a_dream_in_an_instance_does_not_settle_every_prompting[where explicit=explicit and knowsOrigin=knowsOrigin and impulse=impulse and message=message and movement=movement, OF assms])

lemma an_unrealized_causal_alternative_can_differ_from_the_one_on_which_the_prophetic_claim_is_true:
  fixes actual :: "'w"
    and taught occurs :: "'w \<Rightarrow> bool"
  assumes "\<forall> w. taught w \<longrightarrow> occurs w"
    "taught actual"
    "\<exists> w. \<not> occurs w"
  shows "occurs actual \<and> (\<exists> w. \<not> occurs w \<and> \<not> taught w) \<and> \<not> (\<forall> w. occurs w)"
  by (rule the_necessity_of_factivity_does_not_make_an_act_necessary_in_all_its_own_causal_alternatives[where actual=actual and known=taught and occurs=occurs, OF assms])

datatype warning_case = Case_Hezekiah | Case_Nineveh
datatype ground_of_warning = Bodily_Condition | Moral_Desert

fun reported_ground where
 "reported_ground Case_Hezekiah = Bodily_Condition"
| "reported_ground Case_Nineveh = Moral_Desert"

datatype changed_course = Ordinary_Course | Additional_Years | City_Repents

fun actual_course where
 "actual_course Case_Hezekiah = Additional_Years"
| "actual_course Case_Nineveh = City_Repents"

fun warranted_threat where
 "warranted_threat Case_Hezekiah Additional_Years = False"
| "warranted_threat Case_Nineveh City_Repents = False"
| "warranted_threat _ _ = True"

definition outcome_if_course_continues :: "warning_case \<Rightarrow> bool" where
 "outcome_if_course_continues c \<longleftrightarrow> warranted_threat c Ordinary_Course"
definition threatened_outcome_in_narrative :: "warning_case \<Rightarrow> bool" where
 "threatened_outcome_in_narrative c \<longleftrightarrow> warranted_threat c (actual_course c)"

lemma the_warnings_to_hezekiah_and_nineveh_differ_in_the_kind_of_ground_named_in_aquinas_reply:
 "reported_ground Case_Hezekiah \<noteq> reported_ground Case_Nineveh \<and> (\<forall>c. outcome_if_course_continues c \<and> \<not> threatened_outcome_in_narrative c) \<and> \<not> (\<forall>c. outcome_if_course_continues c \<longrightarrow> threatened_outcome_in_narrative c)"
proof -
 have cases: "\<forall>c. outcome_if_course_continues c \<and> \<not> threatened_outcome_in_narrative c"
   unfolding outcome_if_course_continues_def threatened_outcome_in_narrative_def
   by (metis actual_course.simps warranted_threat.simps warning_case.exhaust)
 from cases show ?thesis by auto
qed

lemma the_syllogism_from_a_necessary_antecedent_is_valid_if_its_two_premises_range_over_the_same_cases:
  fixes eligible declared occurs :: "'w \<Rightarrow> bool"
  assumes "\<forall> w. eligible w \<longrightarrow> declared w"
    "\<forall> w. eligible w \<longrightarrow> declared w \<longrightarrow> occurs w"
  shows "\<forall> w. eligible w \<longrightarrow> occurs w"
  by (rule modal_closure_is_valid_when_the_known_antecedent_and_the_consequent_keep_one_scope[where eligible=eligible and foreknown=declared and occurs=occurs, OF assms])

lemma cassiodoruss_claim_of_unshaken_truth_excludes_falsehood_in_a_genuinely_taught_prophetic_statement:
  fixes prophetic taught trueOf :: "'p \<Rightarrow> bool"
    and ground :: "'p \<Rightarrow> 'g"
    and firstTruth :: "'g"
  assumes "\<forall> p. prophetic p \<longrightarrow> taught p"
    "\<forall> p. taught p \<longrightarrow> ground p = firstTruth"
    "\<forall> p. ground p = firstTruth \<longrightarrow> trueOf p"
  shows "\<forall> p. \<not> trueOf p \<longrightarrow> \<not> prophetic p"
  by (rule a_false_enunciation_cannot_derive_from_the_first_truth_as_prophetic_teaching[where prophetic=prophetic and taught=taught and trueOf=trueOf and ground=ground and firstTruth=firstTruth, OF assms])

lemma infallible_foreknowledge_and_the_contingency_of_the_event_in_its_created_causes_can_have_different_domains:
  fixes actual other :: "'w"
    and preservesPresent causalAlternative occurs :: "'w \<Rightarrow> bool"
  assumes "preservesPresent actual"
    "\<forall> w. preservesPresent w \<longrightarrow> occurs w"
    "causalAlternative other \<and> \<not> occurs other"
  shows "occurs actual \<and> (\<forall> w. preservesPresent w \<longrightarrow> occurs w) \<and> \<not> (\<forall> w. causalAlternative w \<longrightarrow> occurs w)"
  by (rule necessity_under_the_present_divine_view_and_necessity_over_proximate_alternatives_have_distinct_domains[where actual=actual and other=other and preservingPresent=preservesPresent and proximalAlternative=causalAlternative and occurs=occurs, OF assms])

lemma a_warning_reporting_the_order_of_causes_can_be_true_when_the_report_is_not_an_unqualified_prediction_of_the_final_outcome:
 "(outcome_if_course_continues Case_Hezekiah \<and> \<not> threatened_outcome_in_narrative Case_Hezekiah) \<and> (outcome_if_course_continues Case_Nineveh \<and> \<not> threatened_outcome_in_narrative Case_Nineveh) \<and> reported_ground Case_Hezekiah \<noteq> reported_ground Case_Nineveh"
 using the_warnings_to_hezekiah_and_nineveh_differ_in_the_kind_of_ground_named_in_aquinas_reply by blast

lemma necessity_of_a_prophetic_statement_under_the_divine_present_does_not_transfer_to_every_proximate_causal_alternative:
  fixes actual other :: "'w"
    and preservesPresent causalAlternative occurs :: "'w \<Rightarrow> bool"
  assumes "preservesPresent actual"
    "\<forall> w. preservesPresent w \<longrightarrow> occurs w"
    "causalAlternative other \<and> \<not> occurs other"
  shows "occurs actual \<and> (\<forall> w. preservesPresent w \<longrightarrow> occurs w) \<and> \<not> (\<forall> w. causalAlternative w \<longrightarrow> occurs w)"
  by (rule infallible_foreknowledge_and_the_contingency_of_the_event_in_its_created_causes_can_have_different_domains[where actual=actual and other=other and preservesPresent=preservesPresent and causalAlternative=causalAlternative and occurs=occurs, OF assms])

end
