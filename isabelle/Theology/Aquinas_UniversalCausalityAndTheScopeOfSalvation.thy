theory Aquinas_UniversalCausalityAndTheScopeOfSalvation
  imports Aquinas_ReasonsForWorksAndCausesOfWilling
begin

lemma individual_universal_willing_and_an_unsaved_person_would_refute_unrestricted_efficacy:
  fixes saved salvationWilled :: "'kind \<Rightarrow> bool"
  assumes "\<forall> p. salvationWilled p"
    "\<exists> p. \<not> saved p"
  shows "\<not> (\<forall> p. salvationWilled p \<longrightarrow> saved p)"
  using assms by auto

lemma extending_the_range_of_knowledge_to_the_range_of_willing_would_include_an_unrealized_good:
  fixes unmade :: "'kind"
    and possibleGood willed carriedOut :: "'kind \<Rightarrow> bool"
  assumes "possibleGood unmade"
    "\<not> carriedOut unmade"
    "\<forall> x. possibleGood x \<longrightarrow> willed x"
  shows "\<exists> x. willed x \<and> \<not> carriedOut x"
  using assms by auto

lemma an_impaired_leg_can_frustrate_an_immediate_motor_power_where_its_intended_motion_depends_on_that_leg:
  fixes patient :: "'kind"
    and motivePower legAdequate walks :: "'kind \<Rightarrow> bool"
  assumes "motivePower patient"
    "\<not> legAdequate patient"
    "\<forall> p. walks p \<longrightarrow> legAdequate p"
  shows "\<not> (\<forall> p. motivePower p \<longrightarrow> walks p)"
  using assms by auto

lemma the_psalms_universal_of_divine_action_reaches_any_work_unconditionally_willed:
  fixes work :: "'kind"
    and willedAbsolutely carriedOut unfulfilled :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. willedAbsolutely x \<longrightarrow> carriedOut x"
    "\<forall> x. unfulfilled x \<longrightarrow> \<not> carriedOut x"
    "willedAbsolutely work"
  shows "carriedOut work \<and> \<not> unfulfilled work"
  using assms by auto

lemma a_particular_form_can_be_absent_from_an_existing_thing_whereas_being_cannot_be_absent_in_the_same_respect:
  fixes stone :: "'kind"
    and existsAsThing being living :: "'kind \<Rightarrow> bool"
  assumes "existsAsThing stone \<and> \<not> living stone"
    "\<forall> x. existsAsThing x \<longrightarrow> being x"
  shows "(\<exists> x. being x \<and> \<not> living x) \<and> \<not> (\<exists> x. existsAsThing x \<and> \<not> being x)"
  using assms by auto

lemma an_interfering_natural_cause_remains_within_a_universal_cause_that_includes_every_particular_cause:
  fixes event :: "'person"
    and occurs withinOrder :: "'person \<Rightarrow> bool"
    and particular withinUniversal :: "'kind \<Rightarrow> bool"
    and produces :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "\<forall> x. occurs x \<longrightarrow> (\<exists> c. particular c \<and> produces c x)"
    "\<forall> c. particular c \<longrightarrow> withinUniversal c"
    "\<forall> c x. withinUniversal c \<longrightarrow> produces c x \<longrightarrow> withinOrder x"
    "occurs event"
  shows "withinOrder event"
  using interfering_causes_remain_within_universal_order[where occurs=occurs and particular=particular and universal=withinUniversal and produces=produces and withinOrder=withinOrder, OF assms(1-3)] assms(4) by blast

lemma disobeying_a_precept_can_leave_the_disobedient_person_subject_to_the_order_of_justice:
  fixes wrongdoer :: "'kind"
    and disobeys underJustice actsAsCommanded :: "'kind \<Rightarrow> bool"
  assumes "disobeys wrongdoer"
    "\<forall> p. disobeys p \<longrightarrow> underJustice p"
    "\<forall> p. disobeys p \<longrightarrow> \<not> actsAsCommanded p"
  shows "underJustice wrongdoer \<and> \<not> actsAsCommanded wrongdoer"
  using assms by auto

lemma lombards_augustinian_restriction_to_those_saved_preserves_the_dependency_of_every_salvation:
  fixes unsaved :: "'kind"
    and saved willed :: "'kind \<Rightarrow> bool"
  assumes "\<forall> p. saved p \<longrightarrow> willed p"
    "\<forall> p. willed p \<longrightarrow> saved p"
    "\<not> saved unsaved"
  shows "(\<forall> p. saved p \<longrightarrow> willed p) \<and> \<not> (\<forall> p. willed p)"
  using every_salvation_requires_the_divine_will_without_every_person_being_saved[where unsaved=unsaved and saved=saved and willed=willed, OF assms] .

lemma representation_of_each_human_condition_does_not_require_the_salvation_of_every_individual_in_that_condition:
  fixes unsaved :: "'person"
    and category :: "'person \<Rightarrow> 'kind"
    and saved :: "'person \<Rightarrow> bool"
  assumes "\<forall> k. \<exists> p. category p = k \<and> saved p"
    "\<not> saved unsaved"
  shows "(\<exists> p. category p = category unsaved \<and> saved p) \<and> \<not> (\<forall> p. saved p)"
  using assms by auto

lemma consideration_of_an_individual_as_human_differs_from_considering_the_same_person_with_all_particular_circumstances:
  fixes humanConsideration fullCircumstances :: "'kind"
    and lifeFavored sentenceWilled :: "'kind \<Rightarrow> bool"
  assumes "lifeFavored humanConsideration"
    "sentenceWilled fullCircumstances"
    "\<forall> k. sentenceWilled k \<longrightarrow> \<not> lifeFavored k"
  shows "humanConsideration \<noteq> fullCircumstances \<and> \<not> lifeFavored fullCircumstances"
  using assms by auto

lemma knowledge_of_every_possible_good_leaves_room_for_a_good_that_is_not_willed_to_exist_in_created_nature:
  fixes alternative :: "'kind"
    and exemplarKnown willedInNature produced :: "'kind \<Rightarrow> bool"
  assumes "\<forall> w. exemplarKnown w"
    "\<forall> w. willedInNature w \<longrightarrow> produced w"
    "\<not> produced alternative"
  shows "(\<forall> w. exemplarKnown w) \<and> \<not> (\<forall> w. willedInNature w)"
  using the_exemplar_can_be_present_to_knowledge_in_every_order_while_a_corresponding_product_is_absent_in_one[where alternative=alternative and exemplarKnown=exemplarKnown and willedInNature=willedInNature and produced=produced, OF assms] by blast

lemma a_defective_instrument_cannot_place_its_actual_consequence_outside_every_cause_in_an_inclusive_order:
  fixes obstacle outcome :: "'kind"
    and inOrder :: "'kind \<Rightarrow> bool"
    and produces :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "inOrder obstacle"
    "produces obstacle outcome"
    "\<forall> x y. inOrder x \<longrightarrow> produces x y \<longrightarrow> inOrder y"
  shows "inOrder obstacle \<and> inOrder outcome"
  using assms by auto

end
