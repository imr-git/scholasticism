theory Review_Of_Judgments_And_The_Limits_Of_A_Sentence_Disputed
  imports Truth_Conscience_And_The_Scope_Of_An_Answer_Disputed
begin

lemma the_objection_from_romans_requires_every_appeal_to_amount_to_disobedience:
  fixes appeal repudiatesLawfulAuthority sinful :: "'a \<Rightarrow> bool"
    and request :: "'a"
  assumes "appeal request"
    "\<forall> a. appeal a \<longrightarrow> repudiatesLawfulAuthority a"
    "\<forall> a. repudiatesLawfulAuthority a \<longrightarrow> sinful a"
  shows "sinful request"
  using assms by blast

lemma the_objection_from_arbitration_depends_on_transferring_a_restriction_to_the_ordinary_forum:
  fixes barsAppeal :: "'f \<Rightarrow> bool"
    and voluntary ordinary :: "'f"
  assumes "barsAppeal voluntary"
    "barsAppeal voluntary \<longrightarrow> barsAppeal ordinary"
  shows "barsAppeal ordinary"
  using assms by blast

lemma a_time_limit_challenges_an_unqualified_assumption_of_permanent_permission:
  fixes permitted :: "'d \<Rightarrow> bool"
    and earlier later :: "'d"
  assumes "permitted earlier"
    "\<not> permitted later"
  shows "\<not> (\<forall> d e. permitted d \<longrightarrow> permitted e)"
  using assms by blast

lemma pauls_appeal_in_acts_supplies_a_scriptural_case_against_the_unqualified_condemnation_of_appeal:
  fixes appeal permissible :: "'a \<Rightarrow> bool"
    and paulsRequest :: "'a"
  assumes "appeal paulsRequest"
    "permissible paulsRequest"
  shows "\<not> (\<forall> a. appeal a \<longrightarrow> \<not> permissible a)"
  using assms by blast

lemma review_under_a_superior_rule_can_be_consistent_with_fidelity_to_lawful_authority:
  fixes seeksReview followsSuperiorRule rejectsLawfulOrder :: "'a \<Rightarrow> bool"
    and petition :: "'a"
  assumes "seeksReview petition"
    "followsSuperiorRule petition"
    "\<forall> a. followsSuperiorRule a \<longrightarrow> \<not> rejectsLawfulOrder a"
  shows "\<not> (\<forall> a. seeksReview a \<longrightarrow> rejectsLawfulOrder a)"
  using assms by blast

lemma voluntary_arbitration_and_ordinary_office_have_distinct_sources_of_jurisdiction:
  fixes appointedByPublicOffice chosenByParties :: "'p \<Rightarrow> bool"
    and judge arbiter :: "'p"
  assumes "appointedByPublicOffice judge"
    "chosenByParties judge"
    "chosenByParties arbiter"
    "\<not> appointedByPublicOffice arbiter"
  shows "appointedByPublicOffice judge \<and> chosenByParties judge \<and> \<not> (\<forall> p. chosenByParties p \<longrightarrow> appointedByPublicOffice p)"
  using assms by blast

lemma the_same_historical_cutoff_gives_some_time_for_review_and_a_later_time_of_finality:
  "(\<exists>day :: nat. 0 < day \<and> day \<le> 10) \<and> (\<forall>day :: nat. 10 < day \<longrightarrow> \<not> day \<le> 10)"
  by (intro conjI, rule exI[of _ "1::nat"], simp_all)

lemma the_objection_from_natural_inclination_needs_an_unrestricted_normative_bridge:
  fixes naturallyInclined lawful :: "'a \<Rightarrow> bool"
    and response :: "'a"
  assumes "naturallyInclined response"
    "\<forall> a. naturallyInclined a \<longrightarrow> lawful a"
  shows "lawful response"
  using assms by blast

lemma the_analogy_from_sirach_depends_on_permission_being_determined_by_a_remote_end_alone:
  fixes purpose :: "'a \<Rightarrow> 'e"
    and permissible :: "'a \<Rightarrow> bool"
    and first second :: "'a"
  assumes "purpose first = purpose second"
    "permissible first"
    "\<forall> a b. purpose a = purpose b \<longrightarrow> permissible a \<longrightarrow> permissible b"
  shows "permissible second"
  using assms by blast

lemma the_proverbs_objection_moves_from_relief_of_a_neighbor_to_concern_for_oneself:
  fixes protectionOwed :: "'p \<Rightarrow> bool"
    and self neighbor :: "'p"
  assumes "protectionOwed neighbor"
    "protectionOwed neighbor \<longrightarrow> protectionOwed self"
  shows "protectionOwed self"
  using assms by blast

lemma the_contrarys_pauline_argument_presupposes_an_authority_acting_within_its_divinely_described_office:
  fixes pronounced just :: "'s \<Rightarrow> bool"
    and unjustSentence :: "'s"
  assumes "pronounced unjustSentence"
    "\<not> just unjustSentence"
  shows "\<not> (\<forall> s. pronounced s \<longrightarrow> just s)"
  using assms by (rule the_pronouncement_of_a_sentence_does_not_alone_establish_its_justice)

lemma reason_and_due_measure_limit_what_can_follow_from_an_inclination_to_preservation:
  fixes naturalInclination dueMeasure lawful :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "naturalInclination act"
    "\<not> dueMeasure act"
    "\<forall> a. lawful a \<longrightarrow> dueMeasure a"
  shows "naturalInclination act \<and> \<not> lawful act"
  using assms by blast

lemma a_judgment_placing_a_person_in_a_passive_role_does_not_assign_them_the_role_of_causing_their_own_death:
  fixes subjectToOutcome owesSelfCausation :: "'p \<Rightarrow> bool"
    and condemned :: "'p"
  assumes "subjectToOutcome condemned"
    "\<not> owesSelfCausation condemned"
  shows "\<not> (\<forall> p. subjectToOutcome p \<longrightarrow> owesSelfCausation p)"
  using assms by blast

lemma the_proverbs_injunction_is_read_within_a_prior_condition_of_justice_for_self_and_neighbor:
  fixes rightfulFor :: "'a \<Rightarrow> 'p \<Rightarrow> bool"
    and consistentWithJustice :: "'a \<Rightarrow> bool"
    and act :: "'a"
    and self neighbor :: "'p"
  assumes "\<forall> a p. rightfulFor a p \<longrightarrow> consistentWithJustice a"
    "\<not> consistentWithJustice act"
  shows "\<not> rightfulFor act self \<and> \<not> rightfulFor act neighbor"
  using assms by blast

end
