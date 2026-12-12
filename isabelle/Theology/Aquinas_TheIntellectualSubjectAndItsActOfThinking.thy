theory Aquinas_TheIntellectualSubjectAndItsActOfThinking
  imports Aquinas_TheInstantOfArrivalAndTheTimeOfAJourney Lombard_Created_Vestige_Arguments
begin

lemma the_active_intellects_being_actual_in_its_substance_yields_identity_with_a_token_act_only_on_an_added_interpretation:
  fixes intellect angel :: "'kind"
    and actualByNature ownAct :: "'kind \<Rightarrow> bool"
    and simpler :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "actualByNature intellect"
    "\<forall> x. actualByNature x \<longrightarrow> ownAct x"
    "simpler angel intellect"
    "\<forall> x y. simpler x y \<longrightarrow> ownAct y \<longrightarrow> ownAct x"
  shows "ownAct intellect \<and> ownAct angel"
  using assms by blast

lemma the_chain_from_understanding_to_life_to_essence_requires_the_same_referent_of_life_at_both_steps:
  fixes act operativeLife subsistingLife essence :: "'kind"
  assumes "act = operativeLife"
    "subsistingLife = essence"
  shows "(act = essence \<longleftrightarrow> operativeLife = subsistingLife)"
  using assms by simp

lemma identical_subject_and_object_determine_a_middle_term_only_if_it_lies_between_them_in_the_requisite_order:
  fixes knower object act :: "nat"
  assumes "knower = object"
    "knower \<le> act \<and> act \<le> object"
  shows "act = knower \<and> act = object"
  using assms by auto

lemma a_created_substances_distinction_from_its_act_of_being_excludes_identity_with_its_operation_if_operation_is_even_further_removed:
  fixes essence being operation :: "'kind"
  assumes "essence \<noteq> being"
    "essence = operation \<longrightarrow> essence = being"
  shows "essence \<noteq> operation \<and> \<not> (essence = being \<and> essence = operation)"
  using assms by blast

lemma the_created_subjects_receptivity_excludes_identity_with_the_actuality_of_its_operative_power_on_the_pure_act_principle:
  fixes angel :: "'person"
    and essence act :: "'person \<Rightarrow> 'kind"
    and receptive pure :: "'person \<Rightarrow> bool"
  assumes "receptive angel"
    "\<forall> x. pure x \<longrightarrow> \<not> receptive x"
    "\<forall> x. essence x = act x \<longrightarrow> pure x"
  shows "\<not> pure angel \<and> essence angel \<noteq> act angel"
  using assms by blast

lemma two_distinct_created_minds_cannot_each_be_unreceived_subsistent_intellection_if_that_account_has_a_unique_bearer:
  fixes first second god :: "'person"
    and essence act :: "'person \<Rightarrow> 'kind"
    and subsistent :: "'person \<Rightarrow> bool"
  assumes "first \<noteq> god \<and> second \<noteq> god"
    "first \<noteq> second"
    "\<forall> x. essence x = act x \<longrightarrow> subsistent x"
    "\<forall> x. subsistent x \<longrightarrow> x = god"
  shows "(essence first \<noteq> act first \<and> essence second \<noteq> act second) \<and> \<not> (subsistent first \<and> subsistent second)"
  using a_created_intellect_is_not_subsistent_intellection[where god=god and substance=essence and operation=act and subsistentIntellect=subsistent] assms by metis

lemma graded_intellectual_perfection_is_inconsistent_with_every_intellect_possessing_the_same_unparticipated_degree:
  fixes first second :: "'kind"
    and grade :: "'kind \<Rightarrow> nat"
    and unreceived :: "'kind \<Rightarrow> bool"
    and full :: "nat"
  assumes "grade first < grade second"
    "\<forall> x. unreceived x \<longrightarrow> grade x = full"
  shows "\<not> (unreceived first \<and> unreceived second) \<and> \<not> (\<forall> x. unreceived x)"
  using assms by (metis less_irrefl)

lemma concomitance_whenever_the_active_power_is_ready_does_not_identify_the_power_with_the_ensuing_exercise:
  fixes active receptive :: "'person"
    and before later :: "'kind"
    and existsAt operating :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> t. existsAt active t \<longrightarrow> operating active t"
    "existsAt receptive before \<and> \<not> operating receptive before"
    "operating receptive later"
  shows "(before \<noteq> later \<and> active \<noteq> receptive) \<and> \<not> (\<forall> x t. existsAt x t \<longrightarrow> operating x t)"
  using assms by metis

lemma the_one_life_of_memory_understanding_and_will_can_be_the_same_bearer_of_distinct_natural_powers:
  fixes memory intellect will :: "'person"
    and mind :: "'kind"
    and bearer :: "'person \<Rightarrow> 'kind"
  assumes "memory \<noteq> intellect"
    "bearer memory = mind \<and> bearer intellect = mind \<and> bearer will = mind"
  shows "(\<exists> f g. f \<noteq> g \<and> bearer f = bearer g) \<and> (bearer will = mind \<and> \<not> (\<forall> f g. bearer f = bearer g \<longrightarrow> f = g))"
  using distinct_faculties_can_belong_to_one_mind[where memory=memory and understanding=intellect and self=mind and bearer=bearer] assms by metis

lemma two_names_for_the_same_operative_exercise_need_not_name_the_essence_of_the_person_who_exercises_it:
  fixes abstractName concreteName exercise essence :: "'kind"
  assumes "abstractName = exercise \<and> concreteName = exercise"
    "exercise \<noteq> essence"
  shows "(abstractName = concreteName \<and> abstractName \<noteq> essence) \<and> concreteName \<noteq> essence"
  using assms by metis

lemma the_one_subject_known_by_itself_can_be_the_source_and_object_of_a_further_act_distinct_from_its_essence:
  fixes angel :: "'person"
    and essence act :: "'person \<Rightarrow> 'kind"
    and knows united :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "knows angel angel"
    "\<forall> x y. knows x y \<longrightarrow> united x y"
    "act angel \<noteq> essence angel"
  shows "(united angel angel \<and> act angel \<noteq> essence angel) \<and> \<not> (\<forall> x. knows x x \<longrightarrow> act x = essence x)"
  using assms by blast

end
