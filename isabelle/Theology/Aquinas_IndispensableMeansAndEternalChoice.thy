theory Aquinas_IndispensableMeansAndEternalChoice
  imports Aquinas_RestInTheGoodAndItsCommunication
begin

lemma the_inference_from_eternal_willing_to_absolute_necessity_requires_a_change_of_quantifier:
  fixes here :: "'person"
    and now :: "'kind"
    and wills :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> t. wills here t"
    "(\<forall> t. wills here t) \<longrightarrow> (\<forall> w t. wills w t)"
  shows "\<forall> w. wills w now"
  using assms by auto

lemma necessity_of_the_end_transfers_to_a_means_only_if_the_means_cannot_be_missing_when_the_end_is_willed:
  fixes willsGoodness willsEffect :: "'kind \<Rightarrow> bool"
  assumes "\<forall> w. willsGoodness w"
    "\<forall> w. willsGoodness w \<longrightarrow> willsEffect w"
  shows "\<forall> w. willsEffect w"
  using assms by auto

lemma excluding_what_is_contrary_to_nature_yields_necessity_only_if_every_noncontrary_act_is_naturally_determined:
  fixes work :: "'kind"
    and contrary naturallyDetermined necessary :: "'kind \<Rightarrow> bool"
  assumes "\<not> contrary work"
    "\<forall> x. \<not> contrary x \<longrightarrow> naturallyDetermined x"
    "\<forall> x. naturallyDetermined x \<longrightarrow> necessary x"
  shows "necessary work"
  using assms by auto

lemma different_available_choices_imply_a_defect_only_if_every_agent_with_alternatives_is_mutable_and_imperfect:
  fixes actual alternative :: "'kind"
    and wills :: "'kind \<Rightarrow> bool"
    and deficient :: "bool"
  assumes "wills actual"
    "\<not> wills alternative"
    "(\<exists> x y. x \<noteq> y \<and> wills x \<and> \<not> wills y) \<longrightarrow> deficient"
  shows "deficient"
  proof -
  have different: "actual \<noteq> alternative" using assms(1,2) by auto
  have witness: "\<exists> x y. x \<noteq> y \<and> wills x \<and> \<not> wills y" using different assms(1,2) by blast
  show ?thesis using assms(3) witness by blast
qed

lemma an_external_determiner_would_be_prior_if_all_open_choices_resulted_from_intrinsic_indetermination:
  fixes god :: "'kind"
    and externallyDetermined intrinsicallyOpen :: "'kind \<Rightarrow> bool"
    and priorTo :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "intrinsicallyOpen god"
    "\<forall> x. intrinsicallyOpen x \<longrightarrow> externallyDetermined x"
    "\<forall> x. externallyDetermined x \<longrightarrow> (\<exists> y. priorTo y x)"
  shows "\<exists> y. priorTo y god"
  using assms by auto

lemma identity_with_one_essence_does_not_by_itself_select_the_comparison_to_object_relations:
  fixes knowledge volition essence object :: "'kind"
    and necessaryRelation :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "knowledge = essence \<and> volition = essence"
    "necessaryRelation knowledge object"
  shows "necessaryRelation volition object"
  using assms by auto

lemma ephesians_provides_a_willed_work_under_counsel_once_aquinas_interprets_counsel_as_excluding_compulsion_to_this_work:
  fixes inheritance :: "'kind"
    and doneByCounsel willed absolutelyNecessary :: "'kind \<Rightarrow> bool"
  assumes "doneByCounsel inheritance"
    "\<forall> x. doneByCounsel x \<longrightarrow> willed x \<and> \<not> absolutelyNecessary x"
  shows "\<not> (\<forall> x. willed x \<longrightarrow> absolutelyNecessary x)"
  using assms by auto

lemma every_natural_number_is_even_or_odd_and_no_number_has_both_remainders:
  fixes n :: "nat"
  shows "(n mod 2 = 0 \<or> n mod 2 = 1) \<and> \<not> (n mod 2 = 0 \<and> n mod 2 = 1)"
  by presburger

lemma the_needs_of_an_end_select_indispensable_means_but_a_journey_on_foot_excludes_a_necessary_horse:
  fixes footJourney :: "'kind"
    and preservesLife usesFood crossesSea usesShip travels usesHorse :: "'kind \<Rightarrow> bool"
  assumes "\<forall> w. preservesLife w \<longrightarrow> usesFood w"
    "\<forall> w. crossesSea w \<longrightarrow> usesShip w"
    "travels footJourney \<and> \<not> usesHorse footJourney"
  shows "(\<forall> w. preservesLife w \<and> crossesSea w \<longrightarrow> usesFood w \<and> usesShip w) \<and> \<not> (\<forall> w. travels w \<longrightarrow> usesHorse w)"
  using assms by auto

lemma given_an_immutable_choice_a_work_remains_willed_throughout_its_order_even_if_another_order_omits_it:
  fixes actual alternative :: "'person"
    and now :: "'kind"
    and wills :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "wills actual now"
    "\<forall> w t v. wills w t \<longrightarrow> wills w v"
    "\<not> wills alternative now"
  shows "(\<forall> t. wills actual t) \<and> \<not> (\<forall> w. wills w now)"
  using necessary_upon_supposition_and_absolute_necessity[where actualHistory=actual and otherHistory=alternative and now=now and wills=wills, OF assms] .

lemma two_eternal_dispositions_can_differ_without_either_history_containing_a_new_act_of_willing:
  fixes actual alternative :: "'person"
    and wills :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> t. \<not> wills actual t"
    "\<forall> t. wills alternative t"
  shows "(\<forall> t. wills alternative t \<and> \<not> wills actual t) \<and> \<not> (\<exists> t v. \<not> wills alternative t \<and> wills alternative v)"
  using a_different_eternal_willing_in_an_alternative_order_need_not_be_a_new_willing_within_that_order[where actual=actual and alternative=alternative and chosen=wills, OF assms] .

lemma necessary_divine_goodness_does_not_force_a_particular_effect_that_can_be_absent_without_loss_of_perfection:
  fixes alternative :: "'kind"
    and goodnessPerfect willsGoodness willsEffect :: "'kind \<Rightarrow> bool"
  assumes "\<forall> w. goodnessPerfect w \<longrightarrow> willsGoodness w"
    "goodnessPerfect alternative \<and> \<not> willsEffect alternative"
  shows "\<not> (\<forall> w. willsGoodness w \<longrightarrow> willsEffect w)"
  using assms by auto

lemma a_voluntary_choice_can_agree_with_nature_without_being_divinely_willed_by_natural_necessity:
  fixes work :: "'kind"
    and contrary necessary voluntary :: "'kind \<Rightarrow> bool"
  assumes "voluntary work"
    "\<forall> x. voluntary x \<longrightarrow> \<not> necessary x \<and> \<not> contrary x"
  shows "\<not> (\<forall> x. necessary x \<or> contrary x)"
  using assms by auto

lemma a_power_may_remain_constant_while_a_contingent_effect_fails_under_different_conditions:
  fixes first second :: "'kind"
    and powerPresent effectOccurs :: "'kind \<Rightarrow> bool"
  assumes "powerPresent first \<and> powerPresent second"
    "effectOccurs first \<and> \<not> effectOccurs second"
  shows "\<not> (\<forall> w. powerPresent w \<longrightarrow> effectOccurs w) \<and> \<not> (\<forall> w. \<not> effectOccurs w \<longrightarrow> \<not> powerPresent w)"
  using assms by auto

lemma requiring_an_external_determiner_for_an_intrinsically_contingent_cause_leaves_a_self_determining_choice_possible:
  fixes god :: "'kind"
    and determinesEffect :: "'kind \<Rightarrow> bool"
    and directsFromOutside :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "determinesEffect god"
    "\<forall> p. \<not> directsFromOutside p god"
  shows "\<not> (\<forall> x. determinesEffect x \<longrightarrow> (\<exists> p. directsFromOutside p x))"
  using assms by auto

lemma the_exemplar_can_be_present_to_knowledge_in_every_order_while_a_corresponding_product_is_absent_in_one:
  fixes alternative :: "'kind"
    and exemplarKnown willedInNature produced :: "'kind \<Rightarrow> bool"
  assumes "\<forall> w. exemplarKnown w"
    "\<forall> w. willedInNature w \<longrightarrow> produced w"
    "\<not> produced alternative"
  shows "(\<forall> w. exemplarKnown w) \<and> \<not> (\<forall> w. willedInNature w) \<and> \<not> (\<forall> w. exemplarKnown w \<longrightarrow> willedInNature w)"
  using assms by auto

end
