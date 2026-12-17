theory Intended_Effects_Nonretaliation_And_Due_Care_Disputed
  imports Self_Love_The_Common_Good_And_Protection_Of_Innocence_Disputed
begin

lemma the_objection_from_augustine_identifies_an_intention_with_every_similar_outward_outcome:
  fixes sameOutcome choosesHarm underWarning :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "sameOutcome act"
    "\<forall> a. sameOutcome a \<longrightarrow> choosesHarm a"
    "\<forall> a. choosesHarm a \<longrightarrow> underWarning a"
  shows "underWarning act"
  using assms by blast

lemma the_temporal_good_for_which_an_act_is_chosen_cannot_excuse_an_act_already_classified_as_intrinsically_wrong:
  fixes canBeLost temporal justifiesIntrinsicWrong :: "'g \<Rightarrow> bool"
    and bodilyLife :: "'g"
  assumes "canBeLost bodilyLife"
    "\<forall> g. canBeLost g \<longrightarrow> temporal g"
    "\<forall> g. temporal g \<longrightarrow> \<not> justifiesIntrinsicWrong g"
  shows "\<not> justifiesIntrinsicWrong bodilyLife"
  using assms by blast

lemma extending_a_clerical_disciplinary_ruling_to_all_laypeople_requires_a_universal_moral_ground:
  fixes clericalRuling universallyMoral extendsToLaity :: "'r \<Rightarrow> bool"
    and citedRule :: "'r"
  assumes "clericalRuling citedRule"
    "\<forall> r. clericalRuling r \<longrightarrow> universallyMoral r"
    "\<forall> r. universallyMoral r \<longrightarrow> extendsToLaity r"
  shows "extendsToLaity citedRule"
  using assms by blast

lemma intending_ones_safety_does_not_excuse_an_act_already_judged_gravely_wrong_under_the_objectors_spiritual_priority:
  fixes graveFault chosenForSafety justified :: "'a \<Rightarrow> bool"
    and deed :: "'a"
  assumes "graveFault deed"
    "chosenForSafety deed"
    "\<forall> a. graveFault a \<longrightarrow> \<not> justified a"
  shows "chosenForSafety deed \<and> \<not> justified deed"
  using assms by blast

lemma the_tree_and_fruit_argument_relies_on_the_scope_assigned_to_pauls_warning_in_romans:
  fixes covered badRoot prohibitedFruit :: "'a \<Rightarrow> bool"
    and deed :: "'a"
  assumes "covered deed"
    "\<forall> a. covered a \<longrightarrow> badRoot a"
    "\<forall> a. badRoot a \<longrightarrow> prohibitedFruit a"
  shows "prohibitedFruit deed"
  using assms by blast

lemma the_historical_exodus_case_challenges_an_inference_from_a_fatal_outcome_alone_to_guilt:
  fixes fatalOutcome imputesGuilt :: "'c \<Rightarrow> bool"
    and citedCase :: "'c"
  assumes "fatalOutcome citedCase \<and> \<not> imputesGuilt citedCase"
  shows "\<not> (\<forall> c. fatalOutcome c \<longrightarrow> imputesGuilt c)"
  using assms by blast

lemma augustines_warning_about_intending_harm_leaves_room_to_distinguish_an_incidental_effect:
  fixes causes intends :: "'a \<Rightarrow> 'e \<Rightarrow> bool"
    and act :: "'a"
    and intended incidental :: "'e"
  assumes "causes act intended"
    "causes act incidental"
    "intends act intended"
    "\<not> intends act incidental"
  shows "(\<exists> e. causes act e \<and> intends act e) \<and> (\<exists> e. causes act e \<and> \<not> intends act e)"
  using assms by (rule two_effects_of_one_act_need_not_share_the_same_intention)

lemma the_words_for_the_sake_of_mark_an_end_of_choice_in_the_replys_reading_of_augustine:
  fixes chosenFor accompanies :: "'a \<Rightarrow> 'e \<Rightarrow> bool"
    and deed :: "'a"
    and unintended :: "'e"
  assumes "accompanies deed unintended"
    "\<not> chosenFor deed unintended"
  shows "\<not> (\<forall> a e. accompanies a e \<longrightarrow> chosenFor a e)"
  using assms by blast

lemma clerical_irregularity_in_the_cited_discipline_does_not_by_itself_establish_personal_fault:
  fixes canonicalIrregularity personallyCulpable :: "'c \<Rightarrow> bool"
    and citedCase :: "'c"
  assumes "canonicalIrregularity citedCase \<and> \<not> personallyCulpable citedCase"
  shows "\<not> (\<forall> c. canonicalIrregularity c \<longrightarrow> personallyCulpable c)"
  using assms by blast

lemma a_directly_chosen_object_and_an_incidental_effect_differ_under_the_description_of_choice:
  fixes selectedAsObject :: "'a \<Rightarrow> 'e \<Rightarrow> bool"
    and deed :: "'a"
    and direct incidental :: "'e"
  assumes "selectedAsObject deed direct"
    "\<not> selectedAsObject deed incidental"
  shows "direct \<noteq> incidental"
  using assms by metis

lemma pauls_warning_is_read_as_rejecting_retaliation_moved_by_vengeance:
  fixes vindictiveReprisal underWarning :: "'a \<Rightarrow> bool"
    and deed :: "'a"
  assumes "vindictiveReprisal deed"
    "\<forall> a. vindictiveReprisal a \<longrightarrow> underWarning a"
  shows "underWarning deed"
  using assms by blast

lemma one_accident_attributed_to_lamech_leaves_open_whether_other_unintended_outcomes_involve_negligence:
  fixes unintended negligent :: "'a \<Rightarrow> bool"
    and lamech otherCase :: "'a"
  assumes "unintended lamech \<and> negligent lamech"
    "unintended otherCase \<and> \<not> negligent otherCase"
  shows "(\<exists> a. unintended a \<and> negligent a) \<and> \<not> (\<forall> a. unintended a \<longrightarrow> negligent a)"
  using assms by blast

lemma a_prior_wrong_and_an_unintended_further_consequence_can_coincide_in_the_exodus_case:
  fixes actionWrong unintendedConsequence :: "'a \<Rightarrow> bool"
    and deed :: "'a"
  assumes "actionWrong deed \<and> unintendedConsequence deed"
  shows "\<not> (\<forall> a. unintendedConsequence a \<longrightarrow> \<not> actionWrong a)"
  using assms by blast

lemma the_objection_from_penal_canons_needs_a_premise_connecting_the_particular_penalty_and_culpability:
  fixes canonicalPenalty culpable :: "'c \<Rightarrow> bool"
    and citedCase :: "'c"
  assumes "canonicalPenalty citedCase"
    "\<forall> c. canonicalPenalty c \<longrightarrow> culpable c"
  shows "culpable citedCase"
  using assms by blast

lemma the_unintended_bad_outcome_in_augustines_example_does_not_prove_negligence_where_due_care_was_exercised:
  fixes unintended dueCare culpablyNegligent :: "'a \<Rightarrow> bool"
    and event :: "'a"
  assumes "unintended event"
    "dueCare event"
    "\<forall> a. culpablyNegligent a \<longrightarrow> \<not> dueCare a"
  shows "unintended event \<and> \<not> culpablyNegligent event"
  using assms by (rule an_unforeseen_outcome_does_not_settle_the_question_of_due_care)

lemma the_reply_adds_a_failure_of_diligence_to_the_unintended_outcome_in_the_account_of_lamech:
  fixes unintended tookDueCare :: "'a \<Rightarrow> bool"
    and caseInPoint :: "'a"
  assumes "unintended caseInPoint \<and> \<not> tookDueCare caseInPoint"
  shows "\<not> (\<forall> a. unintended a \<longrightarrow> tookDueCare a)"
  using assms by blast

lemma an_unintended_further_result_does_not_erase_the_underlying_wrong_in_the_exodus_case:
  fixes independentlyWrong unintendedFurtherEffect blameless :: "'a \<Rightarrow> bool"
    and deed :: "'a"
  assumes "independentlyWrong deed"
    "unintendedFurtherEffect deed"
    "\<forall> a. independentlyWrong a \<longrightarrow> \<not> blameless a"
  shows "unintendedFurtherEffect deed \<and> \<not> blameless deed"
  using assms by blast

record circumstances_of_accident =
  lawful_undertaking :: bool
  exercised_due_care :: bool

definition canonical_ground :: "circumstances_of_accident \<Rightarrow> bool" where
  "canonical_ground c = (\<not> lawful_undertaking c \<or> \<not> exercised_due_care c)"

lemma the_canons_distinguish_a_wrongful_undertaking_from_a_failure_of_care_within_an_otherwise_lawful_undertaking:
  "\<not> canonical_ground c \<longleftrightarrow> lawful_undertaking c \<and> exercised_due_care c"
  unfolding canonical_ground_def by blast

end
