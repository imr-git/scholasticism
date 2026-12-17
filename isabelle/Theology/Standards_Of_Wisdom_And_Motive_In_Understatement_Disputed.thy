theory Standards_Of_Wisdom_And_Motive_In_Understatement_Disputed
  imports Reputation_True_Excellence_And_The_Motive_Of_A_Boast_Disputed Understatement_And_Truth
begin

lemma the_examples_in_proverbs_and_amos_challenge_the_blame_of_understatement_only_if_their_speakers_deny_what_they_know_to_be_true:
  fixes inspired falseSelfDepreciation fault :: "'a \<Rightarrow> bool"
    and utterance :: "'a"
  assumes "inspired utterance"
    "falseSelfDepreciation utterance"
    "\<forall> a. inspired a \<longrightarrow> \<not> fault a"
  shows "\<not> (\<forall> a. falseSelfDepreciation a \<longrightarrow> fault a)"
  using assms by blast

lemma gregorys_praise_of_a_sensitive_conscience_does_not_yet_class_its_judgment_as_a_known_falsehood:
  fixes belowPerfection knowinglyFalse :: "'a \<Rightarrow> bool"
    and avowal :: "'a"
  assumes "belowPerfection avowal"
    "\<forall> a. belowPerfection a \<longrightarrow> knowinglyFalse a"
  shows "knowinglyFalse avowal"
  using assms by blast

lemma a_good_aim_of_avoiding_pride_would_exempt_every_understatement_only_if_it_rectified_any_chosen_act:
  fixes aimsAtHumility permissible :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "aimsAtHumility act"
    "\<forall> a. aimsAtHumility a \<longrightarrow> permissible a"
  shows "permissible act"
  using assms by blast

lemma augustines_case_of_lying_for_humility_inherits_the_defect_of_false_signification:
  fixes lies hasDueSignification goodAct :: "'a \<Rightarrow> bool"
    and statement :: "'a"
  assumes "lies statement"
    "\<forall> a. lies a \<longrightarrow> \<not> hasDueSignification a"
    "\<forall> a. goodAct a \<longrightarrow> hasDueSignification a"
  shows "\<not> goodAct statement"

proof -
  have core: "\<forall>a. lies a \<longrightarrow> \<not> goodAct a"
    by (rule a_good_purpose_cannot_supply_a_missing_due_object[where hasDueSignification=hasDueSignification]) (use assms in auto)+
  from core assms show ?thesis by blast
qed

lemma denial_of_prophetic_descent_is_compatible_with_a_prophetic_call:
  fixes prophetByDescent called :: "'p \<Rightarrow> bool"
    and amos :: "'p"
  assumes "\<not> prophetByDescent amos"
    "called amos"
  shows "\<not> (\<forall> p. called p \<longrightarrow> prophetByDescent p)"
  using assms by blast

lemma failure_against_a_standard_of_perfection_can_be_acknowledged_while_the_ordinary_standard_is_met:
  fixes meetsOrdinary meetsPerfect :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "meetsOrdinary act"
    "\<not> meetsPerfect act"
  shows "\<exists> a. meetsOrdinary a \<and> \<not> meetsPerfect a"
  using assms by blast

lemma the_rule_against_using_false_signification_for_a_good_end_applies_when_the_proposed_end_is_humility:
  fixes lie dueSignification goodAct aimsToAvoidPride :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "lie act"
    "aimsToAvoidPride act"
    "\<forall> a. lie a \<longrightarrow> \<not> dueSignification a"
    "\<forall> a. goodAct a \<longrightarrow> dueSignification a"
  shows "aimsToAvoidPride act \<and> \<not> goodAct act"
  by (rule a_benevolent_end_cannot_by_itself_rectify_the_chosen_false_signification[where lie=lie and dueSignification=dueSignification]) (use assms in auto)+

lemma the_numerical_comparison_between_boasting_and_understatement_establishes_equality_in_the_measure_of_deviation:
  "(4::nat) - 3 = 5 - 4"
  by (rule conjunct2[OF conjunct2[OF four_is_neither_three_nor_five_and_the_two_numerical_errors_are_equal_in_size]])

lemma occasional_overlap_with_boasting_does_not_put_every_understatement_in_the_same_moral_class:
  fixes understatement boasting :: "'a \<Rightarrow> bool"
    and mixed ordinary :: "'a"
  assumes "understatement mixed \<and> boasting mixed"
    "boasting ordinary \<and> \<not> understatement ordinary"
  shows "(\<exists> a. understatement a \<and> boasting a) \<and> \<not> (\<forall> a. boasting a \<longrightarrow> understatement a)"
  using assms by blast

lemma the_case_of_the_lowered_voice_in_proverbs_does_not_identify_the_motive_of_every_ordinary_case:
  fixes lowersVoice malice :: "'a \<Rightarrow> bool"
    and described :: "'a"
  assumes "lowersVoice described"
    "malice described"
  shows "\<exists> a. lowersVoice a \<and> malice a"
  using assms by blast

lemma aristotles_customary_comparison_can_admit_a_case_with_an_opposite_ranking_of_motives:
  fixes understates boasts :: "'a \<Rightarrow> bool"
    and graver :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and deceptive vain :: "'a"
  assumes "understates deceptive"
    "boasts vain"
    "graver deceptive vain"
    "\<forall> a b. graver a b \<longrightarrow> \<not> graver b a"
  shows "\<not> (\<forall> a b. understates a \<longrightarrow> boasts b \<longrightarrow> graver b a)"
  by (rule a_deceptive_motive_can_reverse_the_ordinary_comparison_with_boasting[where deception=deceptive and vanity=vain]) (use assms in auto)+

lemma equal_matter_of_false_self_description_does_not_force_equality_of_motive:
  fixes matter :: "'a \<Rightarrow> 't"
    and motive :: "'a \<Rightarrow> 'g"
    and lower higher :: "'a"
  assumes "matter lower = matter higher"
    "motive lower \<noteq> motive higher"
  shows "\<not> (\<forall> a b. matter a = matter b \<longrightarrow> motive a = motive b)"
  using assms by blast

lemma understatement_of_temporal_excellence_and_boasting_about_spiritual_excellence_can_coincide:
  "\<exists>tc::nat. \<exists>ta::nat. \<exists>sc::nat. \<exists>sa::nat. tc < ta \<and> sa < sc"
  apply (rule exI[where x="1::nat"])
  apply (rule exI[where x="2::nat"])
  apply (rule exI[where x="2::nat"])
  apply (rule exI[where x="1::nat"])
  by simp

lemma the_reply_reads_the_proverb_as_a_restricted_judgment_about_false_humility:
  fixes outwardlyHumble inwardlyDuplicitous fallsUnderWarning :: "'a \<Rightarrow> bool"
    and speaker :: "'a"
  assumes "\<forall> a. fallsUnderWarning a \<longleftrightarrow> outwardlyHumble a \<and> inwardlyDuplicitous a"
    "outwardlyHumble speaker"
    "\<not> inwardlyDuplicitous speaker"
  shows "outwardlyHumble speaker \<and> \<not> fallsUnderWarning speaker"
  using assms by blast

end
