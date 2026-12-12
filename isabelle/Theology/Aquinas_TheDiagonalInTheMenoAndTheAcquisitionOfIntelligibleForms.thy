theory Aquinas_TheDiagonalInTheMenoAndTheAcquisitionOfIntelligibleForms
  imports Aquinas_TheConstitutionOfTheSoulAndTheFormByWhichItKnowsABody
begin

lemma sharing_the_act_of_understanding_does_not_transfer_the_angels_initial_possession_of_a_given_form_to_the_human_learner:
  fixes angel learner :: "'knower"
    and figure :: "'form"
    and intellectual :: "'knower \<Rightarrow> bool"
    and initiallyHas laterHas :: "'knower \<Rightarrow> 'form \<Rightarrow> bool"
  assumes "intellectual angel \<and> intellectual learner"
    "initiallyHas angel figure"
    "\<not> initiallyHas learner figure \<and> laterHas learner figure"
  shows "(intellectual learner \<and> laterHas learner figure) \<and> angel \<noteq> learner \<and> \<not> (\<forall> x. intellectual x \<longrightarrow> initiallyHas x figure)"
  using assms by blast

lemma initial_possession_of_some_form_does_not_imply_initial_possession_of_every_form_to_which_a_subject_is_in_potency:
  fixes present later :: "'form"
    and inPotency actual :: "'form \<Rightarrow> bool"
  assumes "actual present"
    "inPotency later \<and> \<not> actual later"
  shows "(\<exists> f. actual f) \<and> present \<noteq> later \<and> \<not> (\<forall> f. inPotency f \<longrightarrow> actual f)"
  using assms by blast

lemma double_the_side_and_three_feet_both_fail_to_double_the_area_while_four_half_squares_give_eight:
  fixes originalSide twiceSide trialSide halfArea :: "nat"
  assumes "originalSide = 2 \<and> twiceSide = 4 \<and> trialSide = 3 \<and> halfArea = 2"
  shows "(twiceSide * twiceSide \<noteq> 2 * (originalSide * originalSide) \<and> trialSide * trialSide \<noteq> 2 * (originalSide * originalSide)) \<and> (4 * halfArea = 2 * (originalSide * originalSide) \<and> 4 * halfArea = 8)"
  using assms by simp

lemma a_true_response_after_questioning_neither_entails_prior_knowledge_nor_settles_platos_account_of_true_opinion:
  fixes first corrected :: "'stage"
    and correct settled :: "'stage \<Rightarrow> bool"
  assumes "\<not> correct first"
    "correct corrected \<and> \<not> settled corrected"
    "\<forall> s. settled s \<longrightarrow> correct s"
  shows "(\<not> settled first \<and> correct corrected) \<and> first \<noteq> corrected \<and> \<not> (\<forall> s. correct s \<longrightarrow> settled s)"
  using assms by blast

lemma a_tablet_open_to_two_different_inscriptions_need_not_bear_either_of_them_at_the_start:
  fixes first second :: "'mark"
    and possible written :: "'mark \<Rightarrow> bool"
  assumes "possible first \<and> possible second"
    "first \<noteq> second"
    "\<forall> m. \<not> written m"
  shows "(\<exists> x y. possible x \<and> possible y \<and> x \<noteq> y) \<and> \<not> (\<exists> x. written x) \<and> \<not> (\<forall> x. possible x \<longrightarrow> written x)"
  using assms by blast

lemma lack_of_current_operation_entails_lack_of_the_actual_form_only_if_the_relevant_obstruction_is_excluded:
  fixes blocked clear :: "'case"
    and form impeded acts :: "'case \<Rightarrow> bool"
  assumes "form blocked \<and> impeded blocked \<and> \<not> acts blocked"
    "\<not> impeded clear \<and> \<not> acts clear"
    "\<forall> x. form x \<longrightarrow> \<not> impeded x \<longrightarrow> acts x"
  shows "(form blocked \<and> \<not> acts blocked) \<and> \<not> form clear \<and> \<not> (\<forall> x. \<not> acts x \<longrightarrow> \<not> form x)"
  using assms by blast

lemma a_completely_forgotten_claim_fails_the_proposed_test_for_what_is_naturally_known_as_a_first_principle:
  fixes principle conclusion :: "'claim"
    and naturalKnowledge recognizes :: "'claim \<Rightarrow> bool"
  assumes "naturalKnowledge principle"
    "\<forall> x. naturalKnowledge x \<longrightarrow> recognizes x"
    "\<not> recognizes conclusion"
  shows "(recognizes principle \<and> \<not> naturalKnowledge conclusion) \<and> principle \<noteq> conclusion \<and> \<not> (\<forall> x. naturalKnowledge x)"
  using assms by blast

lemma a_natural_union_wholly_preventing_every_operation_native_to_a_power_would_violate_the_teleological_premise_of_the_objection:
  fixes native operative embodied :: "'act \<Rightarrow> bool"
  assumes "\<forall> a. operative a \<longrightarrow> embodied a"
    "\<exists> a. native a \<and> operative a"
  shows "(\<exists> a. native a \<and> embodied a \<and> operative a) \<and> \<not> (\<forall> a. native a \<longrightarrow> embodied a \<longrightarrow> \<not> operative a)"
  using assms by blast

lemma the_lack_of_perceptual_acquaintance_with_colour_excludes_an_innate_store_only_given_a_premise_about_availability:
  fixes learner :: "'learner"
    and colour :: "'content"
    and innate acquainted :: "'learner \<Rightarrow> 'content \<Rightarrow> bool"
    and store :: "bool"
  assumes "store \<longrightarrow> (\<forall> p x. innate p x)"
    "\<forall> p x. innate p x \<longrightarrow> acquainted p x"
    "\<not> acquainted learner colour"
  shows "\<not> store \<and> \<not> innate learner colour"
  proof -
  note h = the_missing_sense_tests_the_innate_species_account[where learner=learner and color=colour and hasInnate=innate and canKnow=acquainted and universalStore=store, OF assms]
  show ?thesis using h assms by blast
qed

lemma sharing_intellectual_activity_leaves_open_whether_the_initial_mode_is_direct_or_reached_by_learning:
  fixes angel soul :: "'person"
    and species mode :: "'person \<Rightarrow> 'kind"
    and direct discursive :: "'kind"
    and canIntuit :: "'person \<Rightarrow> bool"
  assumes "mode angel = direct"
    "mode soul = discursive \<and> canIntuit soul"
    "direct \<noteq> discursive"
    "\<forall> x y. species x = species y \<longrightarrow> mode x = mode y"
  shows "(species angel \<noteq> species soul \<and> canIntuit soul) \<and> \<not> (\<forall> x. canIntuit x \<longrightarrow> mode x = direct)"
  proof -
  note h = discursive_understanding_and_simple_intuition_can_share_a_source_in_wisdom_while_distinguishing_the_natural_modes_of_angel_and_soul[where angel=angel and soul=soul and species=species and mode=mode and direct=direct and discursive=discursive and canIntuit=canIntuit, OF assms]
  show ?thesis using h assms by metis
qed

lemma the_substantial_form_required_to_exist_does_not_make_every_intelligible_form_necessary_for_the_existence_of_an_intellect:
  fixes material learner :: "'subject"
    and first lesson :: "'form"
    and existsAsSubject :: "'subject \<Rightarrow> bool"
    and substantial intelligible :: "'subject \<Rightarrow> 'form \<Rightarrow> bool"
  assumes "existsAsSubject material \<and> substantial material first"
    "existsAsSubject learner \<and> \<not> intelligible learner lesson"
    "\<forall> x. x = material \<longrightarrow> existsAsSubject x \<longrightarrow> (\<exists> f. substantial x f)"
  shows "(\<exists> f. substantial material f) \<and> (existsAsSubject learner \<and> \<not> intelligible learner lesson) \<and> \<not> (\<forall> x. existsAsSubject x \<longrightarrow> (\<forall> f. intelligible x f))"
  using assms by blast

lemma a_demonstration_disclosed_in_order_can_yield_a_correct_later_answer_without_prior_possession_of_its_conclusion:
  fixes initial asked told :: "'stage"
    and graspsPrinciple understandsLink knowsConclusion :: "'stage \<Rightarrow> bool"
  assumes "graspsPrinciple initial \<and> \<not> knowsConclusion initial"
    "graspsPrinciple asked \<and> understandsLink asked"
    "graspsPrinciple told \<and> understandsLink told"
    "\<forall> s. graspsPrinciple s \<longrightarrow> understandsLink s \<longrightarrow> knowsConclusion s"
  shows "(knowsConclusion asked \<and> knowsConclusion told) \<and> \<not> knowsConclusion initial \<and> \<not> (\<forall> s. graspsPrinciple s \<longrightarrow> knowsConclusion s)"
  using assms by blast

end
