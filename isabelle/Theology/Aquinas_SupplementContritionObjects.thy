theory Aquinas_SupplementContritionObjects
  imports Aquinas_AppendixPurificationDebt
begin

definition meetsContritionDefinition :: "('e \<Rightarrow> bool) \<Rightarrow> ('e \<Rightarrow> bool) \<Rightarrow> ('e \<Rightarrow> bool) \<Rightarrow> ('e \<Rightarrow> bool) \<Rightarrow> 'e \<Rightarrow> bool" where
  "meetsContritionDefinition sorrowForSin chosen purposeConfession purposeSatisfaction act = (sorrowForSin act \<and> chosen act \<and> purposeConfession act \<and> purposeSatisfaction act)"

lemma the_cited_definition_contains_voluntary_sorrow_and_both_purposes:
  fixes act :: "'e"
    and sorrowForSin chosen purposeConfession purposeSatisfaction :: "'e \<Rightarrow> bool"
  assumes "meetsContritionDefinition sorrowForSin chosen purposeConfession purposeSatisfaction act"
  shows "(sorrowForSin act \<and> chosen act) \<and> (purposeConfession act \<and> purposeSatisfaction act)"
  using assms unfolding meetsContritionDefinition_def by auto

lemma the_objector_places_mortal_life_itself_under_the_object_of_penitential_sorrow:
  fixes mortalLife :: "'e"
    and penal :: "'e \<Rightarrow> bool"
    and oughtToRepentOf :: "'e \<Rightarrow> bool"
  assumes "penal mortalLife"
      "oughtToRepentOf mortalLife"
  shows "(\<exists> z. penal z \<and> oughtToRepentOf z)"
  using assms by blast

lemma loss_of_virtue_underlies_the_second_argument_for_penal_objects_of_contrition:
  fixes lossOfVirtue :: "'e"
    and penal shouldGrieve objectOfContrition :: "'e \<Rightarrow> bool"
  assumes "penal lossOfVirtue"
      "shouldGrieve lossOfVirtue"
      "(\<forall> x. shouldGrieve x \<longrightarrow> objectOfContrition x)"
  shows "(\<exists> x. penal x \<and> objectOfContrition x)"
  using assms by blast

lemma the_penalty_held_by_the_penitent_is_excluded_under_the_opposed_attitudes_premise:
  fixes penalty :: "'e"
    and voluntarilyHolds grievesAsRepudiated :: "'e \<Rightarrow> bool"
  assumes "voluntarilyHolds penalty"
      "(\<forall> x. grievesAsRepudiated x \<longrightarrow> \<not> voluntarilyHolds x)"
  shows "\<not> grievesAsRepudiated penalty"
  using assms by blast

lemma sorrow_at_the_faults_of_mortal_life_need_not_make_mortality_itself_a_fault:
  fixes life fault :: "'e"
    and occasions :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and properObject :: "'e \<Rightarrow> bool"
  assumes "occasions life fault"
      "properObject fault"
      "\<not> properObject life"
  shows "(\<exists> x y. occasions x y \<and> properObject y \<and> \<not> properObject x)"
  using assms by blast

lemma a_consequence_can_motivate_repudiating_its_cause_without_becoming_that_cause:
  fixes loss fault :: "'e"
    and promptsSorrowOver :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and constitutesFault :: "'e \<Rightarrow> bool"
  assumes "promptsSorrowOver loss fault"
      "constitutesFault fault"
      "\<not> constitutesFault loss"
  shows "loss \<noteq> fault \<and> promptsSorrowOver loss fault"
  using assms by metis

lemma the_objector_extends_contrition_to_inherited_fault_through_a_shared_deformity:
  fixes inherited actual :: "'e"
    and disordered objectOfContrition :: "'e \<Rightarrow> bool"
  assumes "disordered inherited"
      "disordered actual"
      "(\<forall> x. disordered x \<longrightarrow> objectOfContrition x)"
  shows "objectOfContrition inherited \<and> objectOfContrition actual"
  using assms by blast

lemma displeasure_at_alienation_would_be_contrition_if_every_such_displeasure_were_penitential:
  fixes inheritedAlienation :: "'e"
    and separatesFromVision meritsDispleasure properContrition :: "'e \<Rightarrow> bool"
  assumes "separatesFromVision inheritedAlienation"
      "(\<forall> x. separatesFromVision x \<longrightarrow> meritsDispleasure x)"
      "(\<forall> x. meritsDispleasure x \<longrightarrow> properContrition x)"
  shows "properContrition inheritedAlienation"
  using assms by blast

lemma a_remedy_reversing_a_personal_choice_is_not_required_for_a_fault_contracted_without_that_choice:
  fixes inherited :: "'e"
    and contractedByOwnWill requiresReversalOfOwnChoice :: "'e \<Rightarrow> bool"
  assumes "\<not> contractedByOwnWill inherited"
      "(\<forall> x. requiresReversalOfOwnChoice x \<longrightarrow> contractedByOwnWill x)"
  shows "\<not> requiresReversalOfOwnChoice inherited"
  using assms by blast

lemma disorder_without_a_personal_voluntary_origin_does_not_suffice_for_contrition_in_the_strict_sense:
  fixes inherited :: "'e"
    and disordered voluntaryOrigin directObject :: "'e \<Rightarrow> bool"
  assumes "disordered inherited"
      "\<not> voluntaryOrigin inherited"
      "(\<forall> x. directObject x \<longrightarrow> disordered x \<and> voluntaryOrigin x)"
  shows "disordered inherited \<and> \<not> directObject inherited"
  using assms by blast

lemma alienation_and_voluntary_aversion_have_different_extensions:
  fixes inherited :: "'e"
    and alienation voluntaryAversion :: "'e \<Rightarrow> bool"
  assumes "alienation inherited"
      "\<not> voluntaryAversion inherited"
  shows "\<not> ((\<forall> x. alienation x \<longrightarrow> voluntaryAversion x))"
  using assms by blast

lemma sorrow_could_not_heal_envious_sorrow_if_healing_required_a_different_affective_kind:
  fixes contrite envious :: "'e"
    and affectiveKind :: "'e \<Rightarrow> 'f"
    and heals :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "affectiveKind contrite = affectiveKind envious"
      "(\<forall> x y. heals x y \<longrightarrow> affectiveKind x \<noteq> affectiveKind y)"
  shows "\<not> heals contrite envious"
  using assms by blast

lemma what_has_completely_escaped_knowledge_cannot_be_the_present_object_of_an_express_act:
  fixes forgotten :: "'e"
    and presentlyKnown expresslyRepentsOf :: "'e \<Rightarrow> bool"
  assumes "\<not> presentlyKnown forgotten"
      "(\<forall> x. expresslyRepentsOf x \<longrightarrow> presentlyKnown x)"
  shows "\<not> expresslyRepentsOf forgotten"
  using assms by blast

lemma the_objection_depends_on_ignorance_wholly_removing_voluntariness:
  fixes deed :: "'e"
    and doneInIgnorance voluntary callsForContrition :: "'e \<Rightarrow> bool"
  assumes "doneInIgnorance deed"
      "(\<forall> x. doneInIgnorance x \<longrightarrow> \<not> voluntary x)"
      "(\<forall> x. callsForContrition x \<longrightarrow> voluntary x)"
  shows "\<not> callsForContrition deed"
  using assms by blast

lemma a_remaining_venial_fault_would_be_excluded_if_every_proper_object_were_cleared_by_any_contrition:
  fixes lesser :: "'e"
    and persistsAfterThisAct objectOfAnyContrition :: "'e \<Rightarrow> bool"
  assumes "persistsAfterThisAct lesser"
      "(\<forall> x. objectOfAnyContrition x \<longrightarrow> \<not> persistsAfterThisAct x)"
  shows "\<not> objectOfAnyContrition lesser"
  using assms by blast

lemma the_first_part_of_an_applicable_penitential_remedy_extends_to_each_actual_fault:
  fixes actualFault penanceApplies contritionApplies :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. actualFault x \<longrightarrow> penanceApplies x)"
      "(\<forall> x. penanceApplies x \<longrightarrow> contritionApplies x)"
  shows "(\<forall> x. actualFault x \<longrightarrow> contritionApplies x)"
  using assms by blast

lemma remission_via_justification_requires_contrition:
  fixes remitted justifiedByGrace requiresContrition :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. remitted x \<longrightarrow> justifiedByGrace x)"
      "(\<forall> x. justifiedByGrace x \<longrightarrow> requiresContrition x)"
  shows "(\<forall> x. remitted x \<longrightarrow> requiresContrition x)"
  using assms by blast

lemma contrary_elections_can_both_be_realized_in_acts_of_sorrow:
  fixes envy contrition :: "'e"
    and kind :: "'e \<Rightarrow> 'f"
    and approvesEnviousObject :: "'e \<Rightarrow> bool"
  assumes "kind envy = kind contrition"
      "approvesEnviousObject envy"
      "\<not> approvesEnviousObject contrition"
  shows "kind envy = kind contrition \<and> envy \<noteq> contrition"
  using assms by metis

lemma later_recollection_can_restore_the_requirement_of_specific_contrition:
  fixes forgotten recalled :: "'e"
    and specificallyKnown specificDuty generalContritionSuffices :: "'e \<Rightarrow> bool"
  assumes "\<not> specificallyKnown forgotten"
      "specificallyKnown recalled"
      "(\<forall> t. \<not> specificallyKnown t \<longrightarrow> generalContritionSuffices t)"
      "(\<forall> t. specificallyKnown t \<longrightarrow> specificDuty t)"
  shows "generalContritionSuffices forgotten \<and> specificDuty recalled"
  using assms by blast

lemma ignorance_can_be_present_together_with_a_remaining_voluntary_fault:
  fixes caseOfIgnorance :: "'e"
    and ignorant voluntarilyDisordered callsForContrition :: "'e \<Rightarrow> bool"
  assumes "ignorant caseOfIgnorance"
      "voluntarilyDisordered caseOfIgnorance"
      "(\<forall> x. voluntarilyDisordered x \<longrightarrow> callsForContrition x)"
  shows "\<not> ((\<forall> x. ignorant x \<longrightarrow> \<not> callsForContrition x))"
  using assms by blast

lemma the_target_of_a_particular_act_of_contrition_limits_the_inference_from_what_remains:
  fixes mortalAct venialAct :: "'e"
    and remainingLesserFault :: "'e \<Rightarrow> bool"
  assumes "remainingLesserFault mortalAct"
      "\<not> remainingLesserFault venialAct"
  shows "mortalAct \<noteq> venialAct"
  using assms by metis

end
