theory Aquinas_RestInTheGoodAndItsCommunication
  imports Aquinas_EndsInstrumentsAndLivingExemplars
begin

lemma the_objection_from_an_unassigned_end_requires_every_end_of_willing_to_be_other_than_the_agent:
  fixes god :: "'kind"
    and hasWill :: "'kind \<Rightarrow> bool"
    and endOf :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> x. hasWill x \<longrightarrow> (\<exists> y. y \<noteq> x \<and> endOf y x)"
    "\<forall> y. y \<noteq> god \<longrightarrow> \<not> endOf y god"
  shows "\<not> hasWill god"
  using assms by auto

lemma defining_every_appetite_by_an_unpossessed_good_would_exclude_will_from_a_perfect_being:
  fixes god :: "'person"
    and hasWill :: "'person \<Rightarrow> bool"
    and seeks lacks :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> p. hasWill p \<longrightarrow> (\<exists> x. seeks p x \<and> lacks p x)"
    "\<forall> x. \<not> lacks god x"
  shows "\<not> hasWill god"
  using assms by auto

lemma taking_all_will_as_an_externally_moved_mover_would_exclude_it_from_the_first_mover:
  fixes firstMover :: "'kind"
    and wills movedByAnother :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. wills x \<longrightarrow> movedByAnother x"
    "\<not> movedByAnother firstMover"
  shows "\<not> wills firstMover"
  using assms by auto

lemma pauls_instruction_to_discern_gods_will_presupposes_an_object_attributable_to_that_will:
  fixes discernibleAsGodsWill intendedByGod :: "'kind \<Rightarrow> bool"
  assumes "\<exists> x. discernibleAsGodsWill x"
    "\<forall> x. discernibleAsGodsWill x \<longrightarrow> intendedByGod x"
  shows "\<exists> x. discernibleAsGodsWill x \<and> intendedByGod x"
  using assms by auto

lemma inclination_to_an_understood_good_includes_fruition_when_the_perfection_is_already_possessed:
  fixes god :: "'person"
    and goodness :: "'kind"
    and knowsPossessed delights :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and hasWill :: "'person \<Rightarrow> bool"
  assumes "knowsPossessed god goodness"
    "\<forall> p x. knowsPossessed p x \<longrightarrow> delights p x"
    "\<forall> p x. delights p x \<longrightarrow> hasWill p"
  shows "delights god goodness \<and> hasWill god"
  using the_divine_intellect_has_intellectual_appetite[where god=god and good=goodness and knowsPossessedGood=knowsPossessed and delightsIn=delights and hasWill=hasWill, OF assms] .

lemma the_two_conditions_of_an_intelligible_good_explain_the_distinct_acts_of_seeking_and_resting:
  fixes present absent :: "'kind"
    and apprehended possessed sought enjoyed :: "'kind \<Rightarrow> bool"
  assumes "apprehended present \<and> apprehended absent"
    "possessed present \<and> \<not> possessed absent"
    "\<forall> x. apprehended x \<longrightarrow> possessed x \<longrightarrow> enjoyed x"
    "\<forall> x. apprehended x \<longrightarrow> \<not> possessed x \<longrightarrow> sought x"
  shows "enjoyed present \<and> sought absent"
  using assms by auto

lemma goodness_by_essence_can_be_the_end_of_works_without_an_end_beyond_god:
  fixes god goodness work :: "'kind"
    and endOf :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "goodness = god"
    "endOf goodness work"
    "\<forall> x. endOf x god \<longrightarrow> x = god"
  shows "endOf god work \<and> \<not> (\<exists> x. x \<noteq> god \<and> endOf x god)"
  using assms by auto

lemma loving_a_possessed_good_is_an_act_of_the_appetitive_power_without_a_present_lack:
  fixes good :: "'kind"
    and possessed loved enjoyed objectOfAppetite :: "'kind \<Rightarrow> bool"
  assumes "possessed good"
    "\<forall> x. possessed x \<longrightarrow> loved x \<and> enjoyed x"
    "\<forall> x. loved x \<longrightarrow> objectOfAppetite x"
  shows "enjoyed good \<and> \<not> (\<forall> x. objectOfAppetite x \<longrightarrow> \<not> possessed x)"
  using assms by auto

lemma the_principal_object_of_divine_will_does_not_supply_a_mover_distinct_from_its_essence:
  fixes goodness essence will :: "'kind"
    and principallyMoves :: "'kind \<Rightarrow> bool"
  assumes "goodness = essence \<and> will = essence"
    "\<forall> x. principallyMoves x \<longrightarrow> x = goodness"
  shows "\<not> (\<exists> x. principallyMoves x \<and> x \<noteq> will)"
  using assms by auto

lemma the_identity_of_divine_being_and_willing_rules_out_other_objects_only_if_willing_entails_identity_with_its_object:
  fixes god actOfWill other :: "'kind"
    and intentionalObject :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "actOfWill = god"
    "other \<noteq> god"
    "\<forall> x. intentionalObject actOfWill x \<longrightarrow> actOfWill = x"
  shows "\<not> intentionalObject actOfWill other"
  using assms by auto

lemma the_argument_from_an_external_mover_assumes_every_willed_means_is_a_principal_moving_good:
  fixes god effect :: "'kind"
    and willed movesWill :: "'kind \<Rightarrow> bool"
  assumes "effect \<noteq> god"
    "\<forall> x. willed x \<longrightarrow> movesWill x"
    "\<forall> x. x \<noteq> god \<longrightarrow> \<not> movesWill x"
  shows "\<not> willed effect"
  using assms by auto

lemma satisfaction_with_the_principal_good_excludes_a_further_object_only_if_all_willing_is_acquisitive:
  fixes goodness work :: "'kind"
    and willed neededForFulfilment :: "'kind \<Rightarrow> bool"
  assumes "work \<noteq> goodness"
    "\<forall> x. x \<noteq> goodness \<longrightarrow> willed x \<longrightarrow> neededForFulfilment x"
    "\<forall> x. x \<noteq> goodness \<longrightarrow> \<not> neededForFulfilment x"
  shows "\<not> willed work"
  using assms by auto

lemma counting_one_numerically_distinct_volition_per_object_conflicts_with_the_simplicity_of_a_will_for_two_objects:
  fixes god effect :: "'kind"
    and actFor :: "'kind \<Rightarrow> 'kind"
  assumes "god \<noteq> effect"
    "actFor god = actFor effect"
  shows "\<not> (\<forall> x y. actFor x = actFor y \<longrightarrow> x = y)"
  using assms by auto

lemma the_sanctification_of_pauls_addressees_is_an_object_of_divine_willing_distinct_from_god:
  fixes god sanctification :: "'kind"
    and goodOfAddressees willed :: "'kind \<Rightarrow> bool"
  assumes "willed sanctification \<and> goodOfAddressees sanctification"
    "\<forall> x. goodOfAddressees x \<longrightarrow> x \<noteq> god"
  shows "\<exists> x. willed x \<and> x \<noteq> god"
  using assms by auto

lemma communication_of_goodness_yields_a_willed_participant_ordered_to_the_divine_end:
  fixes god effect :: "'kind"
    and creature participates willed :: "'kind \<Rightarrow> bool"
    and orderedTo :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "willed god"
    "\<forall> x. creature x \<longrightarrow> participates x"
    "\<forall> x. participates x \<longrightarrow> willed x \<and> orderedTo x god"
    "creature effect"
  shows "willed god \<and> willed effect \<and> orderedTo effect god"
  using willing_perfection_and_its_communication[where god=god and creature=creature and participant=participates and willed=willed and orderedTo=orderedTo, OF assms(1-3)] assms(4) by blast

lemma the_reality_signified_by_being_and_willing_can_be_one_while_willing_has_an_object_other_than_that_reality:
  fixes being will effect :: "'kind"
    and intends :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "will = being"
    "intends will effect"
    "effect \<noteq> being"
  shows "intends being effect \<and> effect \<noteq> being"
  using assms by auto

lemma lombards_distinction_between_the_will_and_what_is_willed_applies_to_a_created_good:
  fixes god work :: "'kind"
    and willed created :: "'kind \<Rightarrow> bool"
  assumes "willed work"
    "created work"
    "\<not> created god"
  shows "willed work \<and> work \<noteq> god"
  using a_work_can_be_willed_without_being_identical_to_the_will_that_wills_it[where god=god and work=work and willed=willed and created=created, OF assms] .

lemma bitter_medicine_is_willed_for_health_even_when_the_draught_has_no_attraction_of_its_own:
  fixes bitter sweet health :: "'kind"
    and chosenFor :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and desiredByItself selected :: "'kind \<Rightarrow> bool"
  assumes "chosenFor bitter health \<and> chosenFor sweet health"
    "\<not> desiredByItself bitter \<and> desiredByItself sweet"
    "\<forall> x y. chosenFor x y \<longrightarrow> selected x"
  shows "selected bitter \<and> \<not> desiredByItself bitter \<and> (\<exists> x. chosenFor x health \<and> desiredByItself x)"
  using assms by auto

lemma a_sufficient_good_can_explain_willing_another_without_the_other_becoming_necessary_for_fulfilment:
  fixes goodness effect :: "'kind"
    and willed needed :: "'kind \<Rightarrow> bool"
    and willedFor :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "willed effect"
    "\<forall> x. willed x \<longrightarrow> willedFor x goodness"
    "\<forall> x. x \<noteq> goodness \<longrightarrow> \<not> needed x"
    "effect \<noteq> goodness"
  shows "willedFor effect goodness \<and> \<not> needed effect"
  using assms by auto

lemma two_willed_objects_can_terminate_one_volition_when_the_same_goodness_is_their_formal_reason:
  fixes x y goodness :: "'kind"
    and reasonFor actFor :: "'kind \<Rightarrow> 'kind"
  assumes "reasonFor x = goodness \<and> reasonFor y = goodness"
    "\<forall> p. actFor p = actFor (reasonFor p)"
    "x \<noteq> y"
  shows "actFor x = actFor y \<and> x \<noteq> y"
  using assms(1,3) assms(2)[rule_format,of x] assms(2)[rule_format,of y] by simp

end
