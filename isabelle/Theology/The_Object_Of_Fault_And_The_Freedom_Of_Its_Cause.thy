theory The_Object_Of_Fault_And_The_Freedom_Of_Its_Cause
  imports James_On_One_Lawgiver_And_The_Common_Debt_Of_Charity
begin

lemma the_proverbial_comparison_of_adultery_and_theft_refutes_an_unqualified_ranking_by_bodily_and_spiritual_pleasure:
  fixes adultery theft :: "'a"
    and carnal spiritual :: "'a \<Rightarrow> bool"
    and gravity :: "'a \<Rightarrow> nat"
  assumes "carnal adultery \<and> spiritual theft"
    "gravity theft < gravity adultery"
  shows "\<not> (\<forall> x y. carnal x \<longrightarrow> spiritual y \<longrightarrow> gravity x < gravity y)"
  using assms by (metis less_asym)

lemma the_person_wronged_in_adultery_introduces_a_feature_of_injustice_beyond_the_classification_by_pleasure:
  fixes adultery theft :: "'a"
    and wrongs :: "'a \<Rightarrow> 'o"
    and worth :: "'o \<Rightarrow> nat"
    and carnal :: "'a \<Rightarrow> bool"
  assumes "carnal adultery"
    "worth (wrongs theft) < worth (wrongs adultery)"
  shows "(carnal adultery \<and> wrongs adultery \<noteq> wrongs theft) \<and> \<not> (wrongs adultery = wrongs theft)"
  using assms by (metis less_irrefl)

lemma the_claim_of_exceptional_satisfaction_in_a_fault_establishes_highest_culpability_only_on_an_additional_measure:
  fixes lust other :: "'a"
    and delight blame :: "'a \<Rightarrow> nat"
  assumes "delight other < delight lust"
    "\<forall> x y. delight x < delight y \<longrightarrow> blame x < blame y"
  shows "blame other < blame lust"
  using assms by blast

lemma a_fault_can_be_preferred_for_its_hold_on_the_agent_without_being_the_gravest_fault:
  fixes bodily other :: "'a"
    and grip preference blame :: "'a \<Rightarrow> nat"
  assumes "grip other < grip bodily"
    "\<forall> x y. grip x < grip y \<longrightarrow> preference x < preference y"
    "blame bodily < blame other"
  shows "preference other < preference bodily \<and> \<not> (\<forall> x y. preference x < preference y \<longrightarrow> blame x < blame y)"
  using assms by (metis less_asym)

lemma the_comparison_of_incontinence_in_desire_and_anger_moves_from_shamefulness_to_culpability_only_if_the_rankings_agree:
  fixes appetite anger :: "'a"
    and shame guilt :: "'a \<Rightarrow> nat"
  assumes "shame anger < shame appetite"
    "\<forall> x y. shame x < shame y \<longrightarrow> guilt x < guilt y"
  shows "guilt anger < guilt appetite"
  using assms by blast

lemma a_degree_of_reproach_grounded_in_sharing_a_pleasure_with_other_animals_need_not_rank_the_voluntary_disorder:
  fixes desire anger :: "'a"
    and shame guilt :: "'a \<Rightarrow> nat"
  assumes "shame anger < shame desire"
    "guilt desire < guilt anger"
  shows "\<not> (\<forall> x y. shame x < shame y \<longrightarrow> guilt x < guilt y)"
  using assms by (metis less_asym)

lemma gregorys_distinction_between_guilt_and_infamy_requires_two_distinct_orderings_when_they_rank_the_same_pair_in_opposite_directions:
  fixes bodily spiritual :: "'a"
    and infamy culpability :: "'a \<Rightarrow> nat"
  assumes "infamy spiritual < infamy bodily"
    "culpability bodily < culpability spiritual"
  shows "\<not> (\<forall> x y. infamy x < infamy y \<longleftrightarrow> culpability x < culpability y)"
  using assms by (metis less_asym)

lemma the_comparison_of_a_bodily_and_a_spiritual_fault_depends_on_holding_other_conditions_fixed_and_on_the_influence_of_antecedent_pressure:
  fixes bodily spiritual :: "'a"
    and comparable greaterPressure lessControl lessCulpable :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "comparable bodily spiritual"
    "\<forall> x y. comparable x y \<longrightarrow> greaterPressure x y"
    "\<forall> x y. greaterPressure x y \<longrightarrow> lessControl x y"
    "\<forall> x y. lessControl x y \<longrightarrow> lessCulpable x y"
  shows "comparable bodily spiritual \<and> lessCulpable bodily spiritual"
proof -
  have g: "greaterPressure bodily spiritual" using assms(1,2) by blast
  note r = the_strength_of_impulse_can_mitigate_culpability[where greaterPressure=greaterPressure and lessControl=lessControl and lessCulpable=lessCulpable and bodily=bodily and spiritual=spiritual, OF g assms(3,4)]
  from assms(1) r show ?thesis by (rule conjI)
qed

lemma greater_external_pressure_can_reduce_imputability_when_it_makes_resistance_more_difficult:
  fixes stronger weaker :: "'a"
    and pressure difficulty imputation :: "'a \<Rightarrow> nat"
  assumes "pressure weaker < pressure stronger"
    "\<forall> x y. pressure x < pressure y \<longrightarrow> difficulty x < difficulty y"
    "\<forall> x y. difficulty x < difficulty y \<longrightarrow> imputation y < imputation x"
  shows "imputation stronger < imputation weaker"
  using assms by blast

lemma a_universal_claim_that_a_stronger_cause_increases_guilt_fails_for_an_extrinsic_cause_that_diminishes_the_voluntary:
  fixes strong weak :: "'a"
    and external guilt :: "'a \<Rightarrow> nat"
  assumes "external weak < external strong"
    "guilt strong < guilt weak"
  shows "\<not> (\<forall> x y. external x < external y \<longrightarrow> guilt x < guilt y)"
  using assms by (metis less_asym)

lemma the_gloss_makes_concupiscence_general_as_a_cause_without_deciding_how_each_increase_of_it_affects_blame:
  fixes strong weak :: "'a"
    and fault desirePresent :: "'a \<Rightarrow> bool"
    and pressure guilt :: "'a \<Rightarrow> nat"
  assumes "\<forall> a. fault a \<longrightarrow> desirePresent a"
    "fault strong \<and> fault weak"
    "pressure weak < pressure strong"
    "guilt strong < guilt weak"
  shows "(desirePresent strong \<and> desirePresent weak) \<and> \<not> (\<forall> x y. pressure x < pressure y \<longrightarrow> guilt x < guilt y)"
  using assms by (metis less_asym)

lemma antecedent_sensory_desire_and_desire_that_follows_an_unrestrained_choice_can_have_opposite_relations_to_imputability:
  fixes pressured deliberate baseline :: "'a"
    and intensity culpability :: "'a \<Rightarrow> nat"
  assumes "intensity baseline < intensity pressured \<and> intensity baseline < intensity deliberate"
    "culpability pressured < culpability baseline"
    "culpability baseline < culpability deliberate"
  shows "(culpability pressured < culpability deliberate \<and> pressured \<noteq> deliberate) \<and> \<not> (\<forall> x y. intensity x < intensity y \<longrightarrow> culpability x < culpability y)"
  using assms by (metis less_asym less_trans less_irrefl)

lemma ignorance_can_lessen_guilt_and_total_absence_of_rational_use_can_exclude_it_when_voluntariness_is_required:
  fixes caseWithoutUse :: "'a"
    and usesReason voluntary culpable :: "'a \<Rightarrow> bool"
  assumes "\<not> usesReason caseWithoutUse"
    "\<forall> a. voluntary a \<longrightarrow> usesReason a"
    "\<forall> a. culpable a \<longrightarrow> voluntary a"
  shows "\<not> culpable caseWithoutUse"
  using assms by blast

lemma a_defect_that_diminishes_voluntariness_has_the_mitigating_effect_when_it_operates_in_that_capacity:
  fixes ignorant knowing :: "'a"
    and control guilt :: "'a \<Rightarrow> nat"
  assumes "control ignorant < control knowing"
    "\<forall> x y. control x < control y \<longrightarrow> guilt x < guilt y"
  shows "guilt ignorant < guilt knowing \<and> ignorant \<noteq> knowing"
  using assms by (metis less_irrefl)

lemma the_counterprinciple_increasing_a_cause_increases_its_effect_yields_more_guilt_for_the_clearly_specified_proper_cause:
  fixes greater lesser :: "'a"
    and degreeOfWill gravity :: "'a \<Rightarrow> nat"
  assumes "degreeOfWill lesser < degreeOfWill greater"
    "\<forall> x y. degreeOfWill x < degreeOfWill y \<longrightarrow> gravity x < gravity y"
  shows "gravity lesser < gravity greater"
  using assms by blast

lemma the_will_as_proper_cause_and_a_pressure_destroying_all_voluntariness_have_different_effects_on_imputability:
  fixes deliberate compelled :: "'a"
    and culpable voluntary whollyInvoluntary :: "'a \<Rightarrow> bool"
  assumes "culpable deliberate"
    "whollyInvoluntary compelled"
    "\<forall> a. whollyInvoluntary a \<longrightarrow> \<not> voluntary a"
    "\<forall> a. culpable a \<longrightarrow> voluntary a"
  shows "(voluntary deliberate \<and> \<not> culpable compelled) \<and> deliberate \<noteq> compelled"
proof -
  note no = complete_involuntariness_excludes_sin[where culpable=culpable and voluntary=voluntary and whollyInvoluntary=whollyInvoluntary and a=compelled, OF assms(2-4)]
  from no assms(1,4) show ?thesis by metis
qed

end
