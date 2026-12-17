theory Truth_Conscience_And_The_Scope_Of_An_Answer_Disputed
  imports False_Accusations_Fault_And_Reciprocal_Justice_Disputed Justice_And_The_Accused Moral_Force_Of_Law
begin

lemma chrysostoms_words_against_self_accusation_do_not_identify_every_answer_as_an_uninvited_accusation:
  fixes selfAccusation requiredAnswer :: "'a \<Rightarrow> bool"
    and response :: "'a"
  assumes "selfAccusation response"
    "\<forall> a. selfAccusation a \<longrightarrow> \<not> requiredAnswer a"
  shows "\<not> requiredAnswer response"
  using assms by blast

lemma the_objector_infers_venial_fault_from_classifying_the_lie_as_purely_helpful:
  fixes aimsAtPreservation purelyHelpful mortal :: "'a \<Rightarrow> bool"
    and statement :: "'a"
  assumes "aimsAtPreservation statement"
    "\<forall> a. aimsAtPreservation a \<longrightarrow> purelyHelpful a"
    "\<forall> a. purelyHelpful a \<longrightarrow> \<not> mortal a"
  shows "\<not> mortal statement"
  using assms by blast

lemma the_objection_assumes_that_a_false_judicial_answer_violates_neither_dimension_of_charity:
  fixes harmsDivineLove harmsNeighborLove mortal :: "'a \<Rightarrow> bool"
    and answer :: "'a"
  assumes "\<not> harmsDivineLove answer"
    "\<not> harmsNeighborLove answer"
    "\<forall> a. mortal a \<longrightarrow> harmsDivineLove a \<or> harmsNeighborLove a"
  shows "\<not> mortal answer"
  using assms by blast

lemma joshua_and_first_corinthians_supply_different_premises_for_the_contrarys_account_of_confession:
  fixes refusesOwedTruth contraryToDivineGlory mortal :: "'a \<Rightarrow> bool"
    and denial :: "'a"
  assumes "refusesOwedTruth denial"
    "\<forall> a. refusesOwedTruth a \<longrightarrow> contraryToDivineGlory a"
    "\<forall> a. contraryToDivineGlory a \<longrightarrow> mortal a"
  shows "mortal denial"
  using assms by blast

lemma a_duty_to_answer_a_question_in_due_form_does_not_make_the_respondent_the_initiator_of_the_proceeding:
  fixes initiates answers :: "'p \<Rightarrow> 'c \<Rightarrow> bool"
    and judge respondent :: "'p"
    and caseInPoint :: "'c"
  assumes "initiates judge caseInPoint"
    "answers respondent caseInPoint"
    "\<not> initiates respondent caseInPoint"
  shows "judge \<noteq> respondent \<and> answers respondent caseInPoint"
  using assms by metis

lemma an_intention_to_preserve_someone_can_coexist_with_injury_to_a_person_whose_due_is_denied:
  fixes preservationIntended deniesDue purelyHelpful :: "'a \<Rightarrow> bool"
    and statement :: "'a"
  assumes "preservationIntended statement"
    "deniesDue statement"
    "\<forall> a. purelyHelpful a \<longrightarrow> \<not> deniesDue a"
  shows "preservationIntended statement \<and> \<not> purelyHelpful statement"
  using assms by blast

lemma a_false_answer_can_injure_the_judges_due_and_expose_the_accuser_to_a_consequence_in_the_proceeding:
  fixes affected :: "'a \<Rightarrow> 'p \<Rightarrow> bool"
    and judge accuser :: "'p"
    and falseAnswer :: "'a"
  assumes "judge \<noteq> accuser"
    "affected falseAnswer judge"
    "affected falseAnswer accuser"
  shows "\<exists> p q. p \<noteq> q \<and> affected falseAnswer p \<and> affected falseAnswer q"
  using assms by blast

lemma the_civil_law_objection_requires_an_inference_from_its_legal_usage_of_permission_to_moral_permission:
  fixes unpunished morallyAllowed :: "'a \<Rightarrow> bool"
    and practice :: "'a"
  assumes "unpunished practice"
    "\<forall> a. unpunished a \<longrightarrow> morallyAllowed a"
  shows "morallyAllowed practice"
  using assms by blast

lemma different_sanctions_for_two_parties_do_not_by_themselves_establish_different_moral_judgments:
  fixes penalized bearsFault :: "'p \<Rightarrow> bool"
    and accuser accused :: "'p"
  assumes "penalized accuser"
    "\<not> penalized accused"
    "\<forall> p. bearsFault p \<longrightarrow> penalized p"
  shows "penalized accuser \<and> \<not> bearsFault accused"
  using assms by blast

lemma the_proverbs_objection_moves_from_avoiding_harm_wisely_to_assuming_that_any_means_of_avoidance_is_wise:
  fixes seeksAvoidance wise sinful :: "'a \<Rightarrow> bool"
    and proposed :: "'a"
  assumes "seeksAvoidance proposed"
    "\<forall> a. seeksAvoidance a \<longrightarrow> wise a"
    "\<forall> a. wise a \<longrightarrow> \<not> sinful a"
  shows "\<not> sinful proposed"
  using assms by blast

lemma the_canonical_oath_against_calumny_requires_a_real_obligation_of_truthfulness_for_the_party_sworn:
  fixes swearsAgainstCalumny obligedToAvoidCalumny :: "'p \<Rightarrow> bool"
    and party :: "'p"
  assumes "swearsAgainstCalumny party"
    "\<forall> p. swearsAgainstCalumny p \<longrightarrow> obligedToAvoidCalumny p"
  shows "obligedToAvoidCalumny party"
  using assms by blast

lemma the_limits_of_human_law_leave_some_moral_faults_outside_its_civil_prohibitions:
  fixes vice withinPublicCapacity prohibited :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "vice act"
    "\<not> withinPublicCapacity act"
    "\<forall> x. prohibited x \<longrightarrow> withinPublicCapacity x"
  shows "\<not> (\<forall> x. vice x \<longrightarrow> prohibited x)"
  using assms by (rule civil_prohibition_need_not_cover_every_vice)

lemma moral_participation_can_be_attributed_to_an_unpunished_party_as_well_as_to_a_penalized_party:
  fixes consentsToWrong culpable penalized :: "'p \<Rightarrow> bool"
    and party :: "'p"
  assumes "consentsToWrong party"
    "\<forall> p. consentsToWrong p \<longrightarrow> culpable p"
    "\<not> penalized party"
  shows "culpable party \<and> \<not> penalized party"
  using assms by blast

lemma the_appeal_to_prudence_cannot_justify_an_act_incompatible_with_truthfulness:
  fixes prudent calumnious :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "calumnious act"
    "\<forall> a. prudent a \<longrightarrow> \<not> calumnious a"
  shows "\<not> prudent act"
  using assms by blast

end
