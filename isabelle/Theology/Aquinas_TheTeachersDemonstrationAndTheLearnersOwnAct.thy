theory Aquinas_TheTeachersDemonstrationAndTheLearnersOwnAct
  imports Aquinas_TheRangeOfProvidenceAndTheEffectsOfSecondaryCauses
begin

lemma the_reservation_of_divine_honor_to_one_teacher_does_not_exclude_a_human_teacher_in_a_ministerial_role:
  fixes master guide :: "'agent"
    and principal minister divineHonor :: "'agent \<Rightarrow> bool"
  assumes "principal master"
    "minister guide \<and> \<not> principal guide"
    "\<forall> x. divineHonor x \<longrightarrow> principal x"
  shows "(principal master \<and> minister guide \<and> \<not> divineHonor guide) \<and> \<not> (\<forall> x. minister x \<longrightarrow> divineHonor x)"
  using assms by blast

lemma teaching_that_guides_a_pupils_act_can_produce_learning_without_communicating_a_quality_in_the_manner_of_heat:
  fixes teaching :: "'work"
    and guides produces imprints :: "'work \<Rightarrow> bool"
  assumes "guides teaching"
    "\<forall> x. guides x \<longrightarrow> produces x"
    "\<not> imprints teaching"
  shows "(produces teaching \<and> \<not> imprints teaching) \<and> \<not> (\<forall> x. produces x \<longrightarrow> imprints x)"
  using assms by blast

lemma the_teacher_can_assist_the_use_of_an_intellectual_light_and_a_representation_without_being_the_source_of_both:
  fixes pupil teacher :: "'agent"
    and possessesLight forms directs givesLight :: "'agent \<Rightarrow> bool"
  assumes "possessesLight pupil \<and> forms pupil"
    "directs teacher \<and> \<not> givesLight teacher"
  shows "(possessesLight pupil \<and> forms pupil \<and> directs teacher) \<and> \<not> (\<forall> x. directs x \<longrightarrow> givesLight x)"
  using assms by blast

lemma uninterpreted_words_and_understood_examples_have_different_conditions_for_informing_a_learner:
  fixes greek exampleSign :: "'sign"
    and understood indicatesNew :: "'sign \<Rightarrow> bool"
  assumes "\<not> understood greek"
    "understood exampleSign \<and> indicatesNew exampleSign"
  shows "(greek \<noteq> exampleSign \<and> (\<exists> s. understood s \<and> indicatesNew s)) \<and> \<not> (\<forall> s. understood s \<longrightarrow> \<not> indicatesNew s)"
  using assms by metis

lemma pauls_commission_as_teacher_of_the_nations_provides_a_human_witness_against_the_absolute_exclusion_of_teaching:
  fixes paul :: "'agent"
    and human appointed teacher :: "'agent \<Rightarrow> bool"
  assumes "human paul"
    "appointed paul"
    "\<forall> x. appointed x \<longrightarrow> teacher x"
  shows "(\<exists> x. human x \<and> teacher x) \<and> \<not> (\<forall> x. human x \<longrightarrow> \<not> teacher x)"
  using assms by blast

lemma agreement_about_one_known_truth_can_survive_the_failure_of_the_hypothesis_of_one_numerically_identical_habit_of_science:
  fixes teacher pupil :: "'agent"
    and science mind :: "'agent \<Rightarrow> 'habit"
    and objectKnown :: "'agent \<Rightarrow> 'fact"
    and physical :: "bool"
  assumes "objectKnown teacher = objectKnown pupil"
    "mind teacher \<noteq> mind pupil"
    "\<not> physical"
    "\<forall> x y. science x = science y \<longrightarrow> mind x = mind y"
  shows "objectKnown teacher = objectKnown pupil \<and> \<not> (physical \<or> science teacher = science pupil)"
  using treating_instruction_as_transfer_of_one_numerically_identical_science_would_require_a_shared_subject[where teacher=teacher and learner=pupil and science=science and intellect=mind and immediateGeneration=physical] assms by blast

lemma a_correct_answer_after_questioning_and_the_ability_to_learn_it_need_not_be_an_initial_science_recovered_from_memory:
  fixes first corrected :: "'stage"
    and correct settled able :: "'stage \<Rightarrow> bool"
  assumes "\<not> correct first"
    "correct corrected \<and> \<not> settled corrected"
    "\<forall> s. settled s \<longrightarrow> correct s"
    "able first"
  shows "(able first \<and> \<not> settled first \<and> correct corrected) \<and> \<not> (\<forall> s. correct s \<longrightarrow> settled s)"
  using a_true_response_after_questioning_neither_entails_prior_knowledge_nor_settles_platos_account_of_true_opinion[where first=first and corrected=corrected and correct=correct and settled=settled, OF assms(1-3)] assms(4) by blast

lemma the_physicians_help_and_the_teachers_demonstration_presuppose_an_active_principle_in_the_recipient_where_building_a_house_does_not:
  fixes house health learning :: "'effect"
    and internal external :: "'effect \<Rightarrow> bool"
  assumes "external house \<and> \<not> internal house"
    "external health \<and> internal health"
    "external learning \<and> internal learning"
  shows "(house \<noteq> health \<and> house \<noteq> learning) \<and> (\<exists> e. external e \<and> internal e) \<and> \<not> (\<forall> e. external e \<longrightarrow> \<not> internal e)"
  using assms by metis

lemma supplying_a_known_premise_and_the_order_of_demonstration_can_yield_a_new_conclusion_by_the_pupils_own_inference:
  fixes pupil teacher :: "'agent"
    and premise conclusion :: "'claim"
    and before after :: "'agent \<Rightarrow> 'claim \<Rightarrow> bool"
    and presents canInfer :: "'agent \<Rightarrow> 'claim \<Rightarrow> 'claim \<Rightarrow> bool"
  assumes "before pupil premise"
    "\<forall> x p. before x p \<longrightarrow> after x p"
    "\<not> before pupil conclusion"
    "presents teacher premise conclusion"
    "\<forall> p q. presents teacher p q \<longrightarrow> canInfer pupil p q"
    "\<forall> x p q. after x p \<longrightarrow> canInfer x p q \<longrightarrow> after x q"
  shows "(\<not> before pupil conclusion \<and> after pupil conclusion) \<and> premise \<noteq> conclusion"
  using a_teacher_can_supply_the_order_by_which_a_learner_demonstrates[where pupil=pupil and teacher=teacher and premise=premise and conclusion=conclusion and knows=after and showsConnection=presents and canInfer=canInfer] assms by metis

lemma the_divine_source_of_the_intellectual_light_and_the_outward_ministry_of_the_teacher_are_compatible_in_one_lesson:
  fixes nature light :: "'power"
    and physician teacher god :: "'agent"
    and source helps :: "'agent \<Rightarrow> 'power \<Rightarrow> bool"
  assumes "source god nature \<and> source god light"
    "helps physician nature \<and> helps teacher light"
    "\<not> source teacher light"
  shows "(source god nature \<and> helps physician nature) \<and> (source god light \<and> helps teacher light) \<and> \<not> (\<forall> a p. helps a p \<longrightarrow> source a p)"
  using assms by blast

lemma a_teachers_knowledge_can_direct_the_delivery_of_an_explanation_without_acting_as_an_impressed_quality:
  fixes habit exposition verdict :: "'item"
    and guides helps :: "'item \<Rightarrow> 'item \<Rightarrow> bool"
  assumes "guides habit exposition"
    "helps exposition verdict"
    "habit \<noteq> verdict"
  shows "(\<exists> x. guides habit x \<and> helps x verdict) \<and> habit \<noteq> verdict"
  using assms by blast

lemma the_external_sign_can_prompt_the_pupil_to_form_a_conception_that_the_teacher_does_not_directly_produce:
  fixes teacher pupil :: "'agent"
    and thought :: "'thought"
    and prompts :: "'agent \<Rightarrow> 'agent \<Rightarrow> 'thought \<Rightarrow> bool"
    and forms :: "'agent \<Rightarrow> 'thought \<Rightarrow> bool"
  assumes "prompts teacher pupil thought"
    "\<forall> x y t. prompts x y t \<longrightarrow> forms y t"
    "\<not> forms teacher thought"
  shows "(prompts teacher pupil thought \<and> forms pupil thought \<and> pupil \<noteq> teacher) \<and> \<not> (\<forall> x y t. prompts x y t \<longrightarrow> forms x t)"
  using assms by metis

lemma a_general_prior_grasp_can_ground_new_determinate_knowledge_without_making_the_discoverer_their_own_teacher:
  fixes pupil :: "'agent"
    and target :: "'claim"
    and general exactBefore exactAfter :: "'agent \<Rightarrow> 'claim \<Rightarrow> bool"
    and teaches :: "'agent \<Rightarrow> 'agent \<Rightarrow> 'claim \<Rightarrow> bool"
  assumes "general pupil target \<and> \<not> exactBefore pupil target"
    "exactAfter pupil target"
    "\<forall> x y c. teaches x y c \<longrightarrow> exactBefore x c"
  shows "(general pupil target \<and> exactAfter pupil target \<and> \<not> teaches pupil pupil target) \<and> \<not> (\<forall> x c. exactAfter x c \<longrightarrow> teaches x x c)"
  using assms by blast

end
