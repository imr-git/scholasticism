theory Aquinas_SupplementUnityAndDivisionOfOrders
  imports Aquinas_SupplementIntegrityInAppointmentAndService
begin

lemma greater_dignity_rules_out_multiple_grades_only_if_dignity_sets_a_bound_on_the_number_of_participations:
  fixes ordersCount otherCount :: "nat"
  assumes "otherCount = 1"
      "ordersCount \<le> otherCount"
  shows "ordersCount \<le> 1"
  using assms by simp

lemma counting_multiple_ranks_as_multiple_sacraments_requires_an_injective_assignment_from_rank_to_sacrament:
  fixes priesthood diaconate :: "'e"
    and sacramentOf :: "'e \<Rightarrow> 'f"
  assumes "priesthood \<noteq> diaconate"
      "(\<forall> x y. sacramentOf x = sacramentOf y \<longrightarrow> x = y)"
  shows "sacramentOf priesthood \<noteq> sacramentOf diaconate"
  using assms by blast

lemma the_excellence_of_rule_by_one_excludes_other_offices_only_if_one_ruler_must_hold_every_function_exclusively:
  fixes church :: "'e"
    and singleHead multipleOffices :: "'e \<Rightarrow> bool"
  assumes "singleHead church"
      "(\<forall> x. singleHead x \<longrightarrow> \<not> multipleOffices x)"
  shows "\<not> multipleOffices church"
  using assms by blast

lemma the_body_analogy_transfers_a_plurality_of_functions_to_the_church:
  fixes naturalBody church :: "'e"
    and models :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and diverseFunctions :: "'e \<Rightarrow> bool"
  assumes "models naturalBody church"
      "diverseFunctions naturalBody"
      "(\<forall> x y. models x y \<longrightarrow> diverseFunctions x \<longrightarrow> diverseFunctions y)"
  shows "diverseFunctions church"
  using assms by blast

lemma consecration_of_assistants_under_the_old_order_transfers_under_the_contrarys_comparison_of_ministries:
  fixes oldLaw newLaw :: "'e"
    and greater :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and consecratesAssistants :: "'e \<Rightarrow> bool"
  assumes "consecratesAssistants oldLaw"
      "greater newLaw oldLaw"
      "(\<forall> x y. greater x y \<longrightarrow> consecratesAssistants y \<longrightarrow> consecratesAssistants x)"
  shows "consecratesAssistants newLaw"
  using assms by blast

lemma powers_indexed_by_distinct_principal_acts_can_be_distinct_without_multiplying_the_sacrament:
  fixes first second :: "'e"
    and principalAct :: "'e \<Rightarrow> 'f"
  assumes "principalAct first \<noteq> principalAct second"
  shows "first \<noteq> second"
  using assms by metis

lemma several_distinct_grades_can_be_participations_in_one_sacramental_power:
  fixes priest deacon :: "'e"
    and entirePower :: "'f"
    and participates fullyHolds :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "priest \<noteq> deacon"
      "participates priest entirePower \<and> participates deacon entirePower"
      "fullyHolds priest entirePower \<and> \<not> fullyHolds deacon entirePower"
  shows "(\<exists> p x y. x \<noteq> y \<and> participates x p \<and> participates y p \<and> fullyHolds x p \<and> \<not> fullyHolds y p)"
  using assms by blast

lemma a_unique_holder_of_fullness_can_coexist_with_at_least_one_other_holder_of_a_participated_power:
  fixes king minister :: "'e"
    and fullness participates :: "'e \<Rightarrow> bool"
  assumes "fullness king"
      "(\<forall> x. fullness x \<longrightarrow> x = king)"
      "participates minister \<and> minister \<noteq> king"
  shows "fullness king \<and> (\<exists> x. participates x \<and> \<not> fullness x)"
  using assms by blast

lemma a_three_function_classification_caps_the_number_of_orders_only_if_each_order_has_a_distinct_functional_class:
  fixes x y :: "'e"
    and classOf :: "'e \<Rightarrow> 'f"
  assumes "x \<noteq> y"
      "(\<forall> u v. classOf u = classOf v \<longrightarrow> u = v)"
  shows "classOf x \<noteq> classOf y"
  using assms by blast

lemma silence_about_further_named_grades_excludes_them_only_if_an_independent_name_is_required_for_every_instituted_power:
  fixes grade :: "'e"
    and inApostolicVocabulary institutedPower :: "'e \<Rightarrow> bool"
  assumes "\<not> inApostolicVocabulary grade"
      "(\<forall> x. institutedPower x \<longrightarrow> inApostolicVocabulary x)"
  shows "\<not> institutedPower grade"
  using assms by blast

lemma six_other_sacraments_imply_six_orders_only_with_a_one_to_one_correspondence_of_the_two_counts:
  fixes grades otherSacraments :: "nat"
  assumes "otherSacraments = 6"
      "grades = otherSacraments"
  shows "grades = 6"
  using assms by simp

lemma nine_angelic_ranks_set_a_lower_bound_on_human_grades_only_if_the_two_hierarchies_are_counted_in_the_same_respect:
  fixes humanRanks angelRanks :: "nat"
  assumes "angelRanks = 9"
      "angelRanks \<le> humanRanks"
  shows "9 \<le> humanRanks"
  using assms by simp

lemma proclamation_of_a_distinct_genre_gives_a_distinct_order_only_if_the_liturgical_assignment_is_an_independent_grade:
  fixes psalmody :: "'e"
    and distinctLiteraryMinistry properOrder :: "'e \<Rightarrow> bool"
  assumes "distinctLiteraryMinistry psalmody"
      "(\<forall> x. distinctLiteraryMinistry x \<longrightarrow> properOrder x)"
  shows "properOrder psalmody"
  using assms by blast

lemma charisms_cannot_be_individually_necessary_for_each_grade_if_one_recipient_can_hold_all_grades_without_all_charisms:
  fixes person :: "'e"
    and receivesGrade hasAssignedGift :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and omitted :: "'f"
  assumes "(\<forall> g. receivesGrade person g)"
      "\<not> hasAssignedGift person omitted"
  shows "\<not> ((\<forall> p g. receivesGrade p g \<longrightarrow> hasAssignedGift p g))"
  using assms by blast

lemma a_shared_hierarchical_operation_cannot_exclusively_identify_one_angelic_grade:
  fixes higher lower :: "'e"
    and actOfHierarchy :: "'f"
    and exercises :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "higher \<noteq> lower"
      "exercises higher actOfHierarchy \<and> exercises lower actOfHierarchy"
  shows "\<not> ((\<forall> x y a. exercises x a \<longrightarrow> exercises y a \<longrightarrow> x = y))"
  using assms by blast

lemma one_grade_receiving_the_whole_sevenfold_gift_defeats_an_exclusive_one_gift_per_grade_classification:
  fixes grade :: "'e"
    and wisdom fear :: "'f"
    and bestowedIn :: "'f \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "wisdom \<noteq> fear"
      "(\<forall> g. bestowedIn g grade)"
  shows "\<not> ((\<forall> x y r. bestowedIn x r \<longrightarrow> bestowedIn y r \<longrightarrow> x = y))"
  using assms by blast

datatype eucharistic_ministry_grade = PorterGrade | ReaderGrade | ExorcistGrade | AcolyteGrade | SubdeaconGrade | DeaconGrade | PriestGrade
datatype task_around_the_eucharist = RegulateEntry | InstructCatechumens | RemoveImpediment | PresentMaterial | PrepareVessels | AssistDistribution | Consecrate

fun principal_task_of_grade where
  "principal_task_of_grade PorterGrade = RegulateEntry" |
  "principal_task_of_grade ReaderGrade = InstructCatechumens" |
  "principal_task_of_grade ExorcistGrade = RemoveImpediment" |
  "principal_task_of_grade AcolyteGrade = PresentMaterial" |
  "principal_task_of_grade SubdeaconGrade = PrepareVessels" |
  "principal_task_of_grade DeaconGrade = AssistDistribution" |
  "principal_task_of_grade PriestGrade = Consecrate"

fun minister_for_principal_task where
  "minister_for_principal_task RegulateEntry = PorterGrade" |
  "minister_for_principal_task InstructCatechumens = ReaderGrade" |
  "minister_for_principal_task RemoveImpediment = ExorcistGrade" |
  "minister_for_principal_task PresentMaterial = AcolyteGrade" |
  "minister_for_principal_task PrepareVessels = SubdeaconGrade" |
  "minister_for_principal_task AssistDistribution = DeaconGrade" |
  "minister_for_principal_task Consecrate = PriestGrade"

lemma the_seven_ministries_correspond_bijectively_to_the_eucharistic_tasks_distinguished_in_the_answer:
  "(\<forall>g. minister_for_principal_task (principal_task_of_grade g) = g) \<and>
   (\<forall>t. principal_task_of_grade (minister_for_principal_task t) = t)"
proof
  show "\<forall>g. minister_for_principal_task (principal_task_of_grade g) = g"
    by (rule allI, rename_tac g, case_tac g, simp_all)
  show "\<forall>t. principal_task_of_grade (minister_for_principal_task t) = t"
    by (rule allI, rename_tac t, case_tac t, simp_all)
qed

lemma one_hierarchical_class_can_contain_several_sacramental_grades:
  fixes deacon porter :: "'e"
    and dionysianClass :: "'e \<Rightarrow> 'f"
  assumes "deacon \<noteq> porter"
      "dionysianClass deacon = dionysianClass porter"
  shows "\<not> ((\<forall> x y. dionysianClass x = dionysianClass y \<longrightarrow> x = y))"
  using assms by blast

lemma the_same_minister_can_implicitly_possess_duties_later_assigned_to_distinct_offices:
  fixes deacon laterA laterB :: "'e"
    and taskA taskB :: "'f"
    and assigned :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "assigned deacon taskA \<and> assigned deacon taskB"
      "assigned laterA taskA \<and> assigned laterB taskB"
      "laterA \<noteq> laterB"
  shows "((\<exists> m. assigned m taskA \<and> assigned m taskB)) \<and> ((\<exists> x y. x \<noteq> y \<and> assigned x taskA \<and> assigned y taskB))"
  using assms by blast

lemma multiple_grades_can_have_the_same_principal_sacrament_and_distinct_tasks:
  fixes first second :: "'e"
    and eucharist :: "'f"
    and principalSacrament :: "'e \<Rightarrow> 'f"
    and taskOf :: "'e \<Rightarrow> 'g"
  assumes "principalSacrament first = eucharist \<and> principalSacrament second = eucharist"
      "taskOf first \<noteq> taskOf second"
  shows "(\<exists> x y. principalSacrament x = principalSacrament y \<and> taskOf x \<noteq> taskOf y)"
  using assms by metis

lemma agreement_in_hierarchical_functions_does_not_force_agreement_in_the_mode_of_sacramental_communication:
  fixes human angelic :: "'e"
    and hierarchyUsesThreeFunctions receivesBySensibleSigns :: "'e \<Rightarrow> bool"
  assumes "hierarchyUsesThreeFunctions human \<and> hierarchyUsesThreeFunctions angelic"
      "receivesBySensibleSigns human \<and> \<not> receivesBySensibleSigns angelic"
  shows "\<not> ((\<forall> x y. hierarchyUsesThreeFunctions x \<longrightarrow> hierarchyUsesThreeFunctions y \<longrightarrow> (receivesBySensibleSigns x \<longleftrightarrow> receivesBySensibleSigns y)))"
  using assms by blast

lemma a_task_shared_by_the_choir_without_a_special_eucharistic_relation_can_be_an_attached_office:
  fixes singing :: "'e"
    and assignedTask specialEucharisticRelation properOrder :: "'e \<Rightarrow> bool"
  assumes "assignedTask singing"
      "\<not> specialEucharisticRelation singing"
      "(\<forall> x. properOrder x \<longrightarrow> specialEucharisticRelation x)"
  shows "assignedTask singing \<and> \<not> properOrder singing"
  using assms by blast

end
