theory Contrary_Aims_And_The_Circumstances_Of_Fault
  imports The_Principle_Of_Repair_And_The_Modes_Of_Acting
begin

lemma if_excess_and_deficiency_varied_only_the_intensity_of_one_form_no_distinct_form_would_follow:
  fixes excess defect :: "'a"
    and underlying :: "'a \<Rightarrow> 'f"
    and classify :: "'f \<Rightarrow> 'k"
  assumes "underlying excess = underlying defect"
  shows "classify (underlying excess) = classify (underlying defect)"
  using assms by metis

lemma the_fact_that_friendships_admit_of_more_and_less_does_not_decide_whether_every_friendship_has_the_same_form:
  fixes useful good :: "'a"
    and moreIntense :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and ground :: "'a \<Rightarrow> 'g"
  assumes "moreIntense good useful"
    "ground good \<noteq> ground useful"
  shows "(moreIntense good useful \<and> ground good \<noteq> ground useful) \<and> \<not> (\<forall> a b. moreIntense a b \<longrightarrow> ground a = ground b)"
  using assms by blast

lemma the_analogy_from_understatement_and_overstatement_assumes_the_common_departure_alone_specifies_both_errors:
  fixes over under :: "'a"
    and departs :: "'a \<Rightarrow> bool"
    and kind :: "'a \<Rightarrow> 'k"
  assumes "departs over \<and> departs under"
    "\<forall> x y. departs x \<longrightarrow> departs y \<longrightarrow> kind x = kind y"
  shows "kind over = kind under"
  using assms by blast

lemma a_common_purpose_can_unite_two_false_statements_while_vainglory_and_evasion_can_differentiate_other_false_statements:
  fixes higher lower boast evasion :: "'a"
    and purpose :: "'a \<Rightarrow> 'g"
    and kind :: "'g \<Rightarrow> 'k"
  assumes "purpose higher = purpose lower"
    "purpose boast \<noteq> purpose evasion"
    "\<forall> u v. kind u = kind v \<longrightarrow> u = v"
  shows "kind (purpose higher) = kind (purpose lower) \<and> kind (purpose boast) \<noteq> kind (purpose evasion)"
  using assms by metis

lemma appealing_to_porphyrys_rule_would_make_the_two_excesses_one_kind_only_if_they_belonged_to_one_and_the_same_act:
  fixes prodigal illiberal :: "'a"
    and ownerKind kind :: "'a \<Rightarrow> 'k"
  assumes "ownerKind prodigal = ownerKind illiberal"
    "\<forall> x y. ownerKind x = ownerKind y \<longrightarrow> kind x = kind y"
  shows "kind prodigal = kind illiberal"
  using assms by blast

lemma one_person_can_be_illiberal_in_receiving_and_prodigal_in_giving_under_different_respects:
  fixes receiving giving :: "'a"
    and agent :: "'a \<Rightarrow> 'p"
    and respect :: "'a \<Rightarrow> 'r"
  assumes "agent receiving = agent giving"
    "respect receiving \<noteq> respect giving"
  shows "(agent receiving = agent giving \<and> receiving \<noteq> giving) \<and> \<not> (\<forall> x y. agent x = agent y \<longrightarrow> respect x = respect y)"
  using assms by metis

lemma true_formal_contrariety_between_illiberality_and_prodigality_rules_out_their_identity_in_species:
  fixes prodigal illiberal :: "'a"
    and kind :: "'a \<Rightarrow> 'k"
    and contrary :: "'k \<Rightarrow> 'k \<Rightarrow> bool"
  assumes "contrary (kind prodigal) (kind illiberal)"
    "\<forall> k. \<not> contrary k k"
  shows "kind prodigal \<noteq> kind illiberal"
  using assms by metis

lemma intemperate_love_and_insensible_aversion_to_bodily_pleasures_give_distinct_kinds_when_their_formal_aims_are_contrary:
  fixes intemperate insensible :: "'a"
    and motive :: "'a \<Rightarrow> 'g"
    and kind :: "'a \<Rightarrow> 'k"
    and contrary :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
  assumes "contrary (motive intemperate) (motive insensible)"
    "\<forall> g. \<not> contrary g g"
    "\<forall> x y. kind x = kind y \<longrightarrow> motive x = motive y"
  shows "contrary (motive intemperate) (motive insensible) \<and> kind intemperate \<noteq> kind insensible"
proof -
  note different = excess_and_deficiency_can_have_contrary_objects[where motive=motive and opposed=contrary and excess=intemperate and defect=insensible, OF assms(1,2)]
  from different assms(1,3) show ?thesis by blast
qed

lemma dionysiuss_principle_about_distinct_defects_yields_distinct_species_of_fault_only_if_a_fault_is_classified_simply_as_a_privation:
  fixes x y :: "'a"
    and lostFeature :: "'a \<Rightarrow> 'c"
    and species :: "'a \<Rightarrow> 'k"
  assumes "lostFeature x \<noteq> lostFeature y"
    "\<forall> a b. species a = species b \<longrightarrow> lostFeature a = lostFeature b"
  shows "species x \<noteq> species y"
  using assms by blast

lemma loss_of_two_different_due_circumstances_does_not_force_two_moral_species_when_the_chosen_object_is_one:
  fixes wrongTime wrongPlace :: "'a"
    and missing :: "'a \<Rightarrow> 'c"
    and chosen :: "'a \<Rightarrow> 'o"
    and kind :: "'o \<Rightarrow> 'k"
  assumes "missing wrongTime \<noteq> missing wrongPlace"
    "chosen wrongTime = chosen wrongPlace"
  shows "missing wrongTime \<noteq> missing wrongPlace \<and> kind (chosen wrongTime) = kind (chosen wrongPlace)"
  using assms by metis

lemma circumstantial_specification_of_some_human_acts_carries_over_to_faults_only_if_the_witnesses_are_faults:
  fixes x y :: "'a"
    and human fault :: "'a \<Rightarrow> bool"
    and kind :: "'a \<Rightarrow> 'k"
  assumes "fault x \<and> fault y"
    "\<forall> a. fault a \<longrightarrow> human a"
    "kind x \<noteq> kind y"
  shows "\<exists> u v. human u \<and> human v \<and> fault u \<and> fault v \<and> kind u \<noteq> kind v"
  using assms by blast

lemma if_specification_factors_through_the_object_sought_a_distinction_of_species_requires_a_difference_in_the_motive:
  fixes x y :: "'a"
    and motive :: "'a \<Rightarrow> 'g"
    and kind :: "'g \<Rightarrow> 'k"
  assumes "kind (motive x) \<noteq> kind (motive y)"
  shows "motive x \<noteq> motive y"
  using assms by metis

lemma the_mnemonics_too_early_and_too_much_distinguish_time_and_quantity_under_the_assumption_that_the_dimension_supplies_the_kind:
  fixes early much :: "'a"
    and dimension :: "'a \<Rightarrow> 'c"
    and kind :: "'a \<Rightarrow> 'k"
  assumes "dimension early \<noteq> dimension much"
    "\<forall> x y. kind x = kind y \<longrightarrow> dimension x = dimension y"
  shows "kind early \<noteq> kind much"
  using assms by blast

lemma a_difference_in_what_is_sought_supports_the_distinction_between_eating_impatiently_and_seeking_delicacies:
  fixes early delicate :: "'a"
    and motive :: "'a \<Rightarrow> 'g"
    and kind :: "'a \<Rightarrow> 'k"
  assumes "motive early \<noteq> motive delicate"
    "\<forall> x y. kind x = kind y \<longrightarrow> motive x = motive y"
  shows "kind early \<noteq> kind delicate"
proof -
  from a_circumstance_can_supply_a_new_motive[where motive=motive and species=kind and early=early and delicate=delicate, OF assms(1,2)] show ?thesis .
qed

lemma one_vice_can_go_wrong_in_both_time_and_quantity_so_the_bare_circumstances_do_not_supply_a_disjoint_division:
  fixes caseOfVice :: "'a"
    and wrongTime wrongQuantity :: "'a \<Rightarrow> bool"
  assumes "wrongTime caseOfVice \<and> wrongQuantity caseOfVice"
  shows "(\<exists> a. wrongTime a \<and> wrongQuantity a) \<and> \<not> (\<forall> a. wrongTime a \<longrightarrow> \<not> wrongQuantity a)"
  using assms by blast

lemma several_ways_of_accumulating_money_can_share_one_kind_while_two_attractions_in_eating_can_give_different_kinds:
  fixes wrongTime wrongPlace early delicate :: "'a"
    and motive :: "'a \<Rightarrow> 'g"
    and species :: "'a \<Rightarrow> 'k"
  assumes "motive wrongTime = motive wrongPlace"
    "\<forall> x y. motive x = motive y \<longrightarrow> species x = species y"
    "motive early \<noteq> motive delicate"
    "\<forall> x y. species x = species y \<longrightarrow> motive x = motive y"
  shows "species wrongTime = species wrongPlace \<and> species early \<noteq> species delicate"
proof -
  note d = a_circumstance_can_supply_a_new_motive[where motive=motive and species=species and early=early and delicate=delicate, OF assms(3,4)]
  from assms(1,2) d show ?thesis by blast
qed

end
