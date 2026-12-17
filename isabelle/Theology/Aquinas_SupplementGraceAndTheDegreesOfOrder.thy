theory Aquinas_SupplementGraceAndTheDegreesOfOrder
  imports Aquinas_SupplementDeterminingAnOrdainedPower
begin

lemma an_exclusively_intellectual_remedy_for_ignorance_would_give_no_reason_for_sanctifying_grace:
  fixes order :: "'e"
    and exclusivelyAgainstIgnorance sanctifyingGift :: "'e \<Rightarrow> bool"
  assumes "exclusivelyAgainstIgnorance order"
      "(\<forall> x. exclusivelyAgainstIgnorance x \<longrightarrow> \<not> sanctifyingGift x)"
  shows "\<not> sanctifyingGift order"
  using assms by blast

lemma a_gift_shared_by_all_cannot_explain_the_distinction_of_offices_if_its_presence_is_the_only_criterion:
  fixes minister lay :: "'e"
    and sanctifyingGift holdsOffice :: "'e \<Rightarrow> bool"
  assumes "sanctifyingGift minister \<and> sanctifyingGift lay"
      "holdsOffice minister \<and> \<not> holdsOffice lay"
  shows "\<not> ((\<forall> x. holdsOffice x \<longleftrightarrow> sanctifyingGift x))"
  using assms by blast

lemma what_already_exists_before_ordination_is_not_first_produced_at_ordination_if_the_effect_is_fixed_at_one_level:
  fixes ordinand :: "'e"
    and alreadyInGrace firstReceivesGrace :: "'e \<Rightarrow> bool"
  assumes "alreadyInGrace ordinand"
      "(\<forall> x. firstReceivesGrace x \<longrightarrow> \<not> alreadyInGrace x)"
  shows "\<not> firstReceivesGrace ordinand"
  using assms by blast

lemma the_gifts_signified_by_the_seven_grades_entail_grace_under_the_received_sacramental_premises:
  fixes orders :: "'e"
    and signifiesSevenGifts givesSevenGifts givesGrace :: "'e \<Rightarrow> bool"
  assumes "signifiesSevenGifts orders"
      "(\<forall> r. signifiesSevenGifts r \<longrightarrow> givesSevenGifts r)"
      "(\<forall> r. givesSevenGifts r \<longrightarrow> givesGrace r)"
  shows "givesGrace orders"
  using assms by blast

lemma orders_confers_grace_insofar_as_it_meets_the_new_law_definition_that_makes_a_sacrament_a_cause_of_grace:
  fixes orders :: "'e"
    and newLawSacrament causeOfGrace :: "'e \<Rightarrow> bool"
  assumes "newLawSacrament orders"
      "(\<forall> r. newLawSacrament r \<longrightarrow> causeOfGrace r)"
  shows "causeOfGrace orders"
  using assms by blast

lemma a_commission_to_teach_can_address_the_peoples_ignorance_while_the_minister_still_has_something_to_learn:
  fixes minister people :: "'e"
    and assignedToTeach :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and ignorantOfSomething :: "'e \<Rightarrow> bool"
  assumes "assignedToTeach minister people"
      "ignorantOfSomething minister"
  shows "\<not> ((\<forall> x y. assignedToTeach x y \<longrightarrow> \<not> ignorantOfSomething x))"
  using assms by blast

lemma a_suitable_exercise_of_a_distinctive_gift_can_require_a_grace_common_to_other_members:
  fixes minister :: "'e"
    and suitablyExercises charity sanctifyingGrace :: "'e \<Rightarrow> bool"
  assumes "suitablyExercises minister"
      "(\<forall> x. suitablyExercises x \<longrightarrow> charity x)"
      "(\<forall> x. charity x \<longrightarrow> sanctifyingGrace x)"
  shows "sanctifyingGrace minister"
  using assms by blast

lemma a_positive_increment_is_consistent_with_an_antecedent_measure_already_sufficient_for_membership:
  fixes memberThreshold priorMeasure increment :: "nat"
  assumes "memberThreshold \<le> priorMeasure"
      "0 < increment"
  shows "memberThreshold \<le> priorMeasure \<and> priorMeasure < priorMeasure + increment"
  using assms by simp

lemma assigning_a_minor_order_only_a_bodily_action_would_exclude_character_if_character_requires_spiritual_power:
  fixes minor :: "'e"
    and spiritualMinistry hasCharacter :: "'e \<Rightarrow> bool"
  assumes "\<not> spiritualMinistry minor"
      "(\<forall> x. hasCharacter x \<longrightarrow> spiritualMinistry x)"
  shows "\<not> hasCharacter minor"
  using assms by blast

lemma return_to_lay_status_disproves_character_only_if_a_change_of_status_erases_the_mark:
  fixes cleric :: "'e"
    and mayReturnToLay hasCharacter :: "'e \<Rightarrow> bool"
  assumes "mayReturnToLay cleric"
      "(\<forall> x. hasCharacter x \<longrightarrow> \<not> mayReturnToLay x)"
  shows "\<not> hasCharacter cleric"
  using assms by blast

lemma the_exclusion_of_lower_orders_follows_only_if_the_only_new_character_is_that_of_a_principal_dispenser:
  fixes lower :: "'e"
    and newReceptivePower principalDispenser hasCharacter :: "'e \<Rightarrow> bool"
  assumes "\<not> newReceptivePower lower"
      "\<not> principalDispenser lower"
      "(\<forall> x. hasCharacter x \<longrightarrow> newReceptivePower x \<or> principalDispenser x)"
  shows "\<not> hasCharacter lower"
  using assms by blast

lemma nonrepetition_of_every_order_entails_character_under_the_contrarys_repeatability_principle:
  fixes isOrder repeatable hasCharacter :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. isOrder x \<longrightarrow> \<not> repeatable x)"
      "(\<forall> x. \<not> hasCharacter x \<longrightarrow> repeatable x)"
  shows "(\<forall> x. isOrder x \<longrightarrow> hasCharacter x)"
  using assms by blast

lemma distinction_in_each_grade_yields_character_when_the_distinction_is_a_permanent_sacramental_designation:
  fixes isOrder permanentlySetApart hasCharacter :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. isOrder x \<longrightarrow> permanentlySetApart x)"
      "(\<forall> x. permanentlySetApart x \<longrightarrow> hasCharacter x)"
  shows "(\<forall> x. isOrder x \<longrightarrow> hasCharacter x)"
  using assms by blast

datatype debate_grade = MinorGrade | SacredBelowPriest | PriestlyGrade
datatype extent_of_ordinal_character = PriestOnly | SacredOnly | EveryGrade

fun marks_debate_grade where
  "marks_debate_grade PriestOnly g = (g = PriestlyGrade)" |
  "marks_debate_grade SacredOnly g = (g \<noteq> MinorGrade)" |
  "marks_debate_grade EveryGrade g = True"

lemma the_three_opinions_on_character_diverge_at_the_deacon_and_the_minor_order:
  "marks_debate_grade view PriestlyGrade \<and>
   ((marks_debate_grade view SacredBelowPriest \<and> \<not> marks_debate_grade view MinorGrade) \<longleftrightarrow> view = SacredOnly) \<and>
   ((\<forall>g. marks_debate_grade view g) \<longleftrightarrow> view = EveryGrade)"
proof -
  have witness: "((\<forall>g. marks_debate_grade view g) \<longrightarrow> marks_debate_grade view MinorGrade)" by blast
  from witness show ?thesis by (cases view) auto
qed

lemma the_porters_action_can_be_bodily_in_execution_and_ordered_to_sacramental_distribution:
  fixes porterAct :: "'e"
    and bodily servesAccess spiritualOfficeRequired :: "'e \<Rightarrow> bool"
  assumes "bodily porterAct \<and> servesAccess porterAct"
      "(\<forall> x. servesAccess x \<longrightarrow> spiritualOfficeRequired x)"
  shows "bodily porterAct \<and> spiritualOfficeRequired porterAct"
  using assms by blast

lemma no_reordination_on_return_can_evidence_an_enduring_character_despite_a_lay_interval:
  fixes formerCleric :: "'e"
    and hadLayInterval reordainedOnReturn retainedMark :: "'e \<Rightarrow> bool"
  assumes "hadLayInterval formerCleric"
      "\<not> reordainedOnReturn formerCleric"
      "(\<forall> x. \<not> retainedMark x \<longrightarrow> reordainedOnReturn x)"
  shows "hadLayInterval formerCleric \<and> retainedMark formerCleric"
  using assms by blast

end
