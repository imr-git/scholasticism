theory Aquinas_SupplementIteratedAffinity
  imports Aquinas_SupplementAffinityAndPublicHonesty
begin

lemma the_older_prohibitions_reported_for_a_relatives_widow_imply_true_affinity_only_if_public_honesty_is_excluded_as_a_ground:
  fixes widow :: "'e"
    and prohibited firstKindAffinity :: "'e \<Rightarrow> bool"
  assumes "prohibited widow"
      "(\<forall> x. prohibited x \<longrightarrow> firstKindAffinity x)"
  shows "firstKindAffinity widow"
  using assms by blast

lemma equal_degree_numbers_transmit_the_causal_role_of_blood_kinship_only_if_the_degree_exhausts_the_kind_of_tie:
  fixes kin affinity :: "'e"
    and degree :: "'e \<Rightarrow> nat"
    and causesFirstKind :: "'e \<Rightarrow> bool"
  assumes "degree kin = degree affinity"
      "causesFirstKind kin"
      "(\<forall> x y. degree x = degree y \<longrightarrow> causesFirstKind x \<longrightarrow> causesFirstKind y)"
  shows "causesFirstKind affinity"
  using assms by blast

lemma transitivity_of_identity_can_transfer_a_connection_only_if_the_intermediate_identifications_hold_in_every_relevant_respect:
  fixes first middle last :: "'e"
    and profile :: "'e \<Rightarrow> nat"
  assumes "profile first = profile middle"
      "profile middle = profile last"
  shows "profile first = profile last"
  using assms by simp

lemma a_general_closure_rule_is_refuted_if_it_would_forbid_marriage_to_either_of_two_women_in_the_reported_counterexample:
  fixes first second :: "'e"
    and bothAssociated barred :: "'e \<Rightarrow> bool"
  assumes "bothAssociated first \<and> bothAssociated second"
      "\<not> barred first"
  shows "\<not> ((\<forall> x. bothAssociated x \<longrightarrow> barred x))"
  using assms by blast

lemma an_unrestricted_closure_rule_for_a_widows_later_husband_would_give_a_relation_even_to_the_deceased_earlier_husband:
  fixes earlierHusband :: "'e"
    and linkedThroughWife secondKind :: "'e \<Rightarrow> bool"
  assumes "linkedThroughWife earlierHusband"
      "\<not> secondKind earlierHusband"
  shows "\<not> ((\<forall> x. linkedThroughWife x \<longrightarrow> secondKind x))"
  using assms by blast

lemma the_argument_from_a_stronger_tie_requires_monotonicity_across_distinct_kinds_of_extension:
  fixes bloodSide affineSide :: "'e"
    and strength :: "'e \<Rightarrow> nat"
    and transfersTie :: "'e \<Rightarrow> bool"
  assumes "strength affineSide < strength bloodSide"
      "\<not> transfersTie bloodSide"
      "(\<forall> x y. strength x < strength y \<longrightarrow> transfersTie x \<longrightarrow> transfersTie y)"
  shows "\<not> transfersTie affineSide"
  using assms by blast

datatype kinship_account = KinshipAccount nat nat
fun married_extension :: "kinship_account \<Rightarrow> kinship_account" where
 "married_extension (KinshipAccount n d) = KinshipAccount (Suc n) d"
fun generation_extension :: "kinship_account \<Rightarrow> kinship_account" where
 "generation_extension (KinshipAccount n d) = KinshipAccount n (Suc d)"
fun kind_formerly_included :: "kinship_account \<Rightarrow> bool" where
 "kind_formerly_included (KinshipAccount n d) = (0 < n \<and> n \<le> 3)"
fun kind_later_included :: "kinship_account \<Rightarrow> bool" where
 "kind_later_included (KinshipAccount n d) = (n = 1)"
lemma adding_marriages_changes_affinity_kind_while_an_added_generation_preserves_kind_and_changes_degree:
 "let blood = KinshipAccount 0 d; first = married_extension blood; second = married_extension first;
      third = married_extension second in
  kind_later_included first \<and> kind_formerly_included second \<and> kind_formerly_included third \<and>
  \<not> kind_later_included second \<and> \<not> kind_later_included third \<and>
  generation_extension first = KinshipAccount 1 (Suc d)"
 by (simp add: Let_def)

lemma the_same_degree_does_not_make_a_marital_step_equivalent_to_a_step_of_generation:
  fixes marriage generation :: "'e"
    and altersKind preservesDegree :: "'e \<Rightarrow> bool"
  assumes "altersKind marriage \<and> preservesDegree marriage"
      "\<not> altersKind generation \<and> \<not> preservesDegree generation"
  shows "((\<exists> x. altersKind x \<and> preservesDegree x)) \<and> ((\<exists> x. \<not> altersKind x \<and> \<not> preservesDegree x))"
  using assms by blast

lemma identity_of_the_degree_does_not_entail_identity_of_kind_between_a_wife_and_her_husbands_blood_relative:
  fixes kin affine :: "'e"
    and kind degree :: "'e \<Rightarrow> nat"
  assumes "degree kin = degree affine"
      "kind kin \<noteq> kind affine"
  shows "\<not> ((\<forall> x y. degree x = degree y \<longrightarrow> kind x = kind y))"
  using assms by blast

lemma without_a_first_kind_link_to_the_shared_partner_the_two_further_affinal_steps_in_the_objection_do_not_begin:
  fixes first second proposed :: "'e"
    and hasFirst hasSecond hasThird :: "'e \<Rightarrow> bool"
  assumes "\<not> hasFirst first"
      "hasSecond second \<longrightarrow> hasFirst first"
      "hasThird proposed \<longrightarrow> hasSecond second"
  shows "\<not> hasSecond second \<and> \<not> hasThird proposed"
  using assms by blast

lemma the_second_husband_does_not_acquire_second_kind_affinity_to_the_first_when_the_wife_was_never_his_first_kind_affine:
  fixes firstHusband secondHusband :: "'e"
    and firstKindThroughWife secondKindThroughWife :: "'e \<Rightarrow> bool"
  assumes "\<not> firstKindThroughWife firstHusband"
      "secondKindThroughWife secondHusband \<longrightarrow> firstKindThroughWife firstHusband"
  shows "\<not> secondKindThroughWife secondHusband"
  using assms by blast

lemma an_affines_child_and_new_spouse_supply_forward_extensions_while_a_parent_or_brother_need_not_supply_either:
  fixes child husband father brother :: "'e"
    and addedByBirth addedByMarriage :: "'e \<Rightarrow> bool"
  assumes "addedByBirth child \<and> addedByMarriage husband"
      "(\<not> addedByBirth father \<and> \<not> addedByMarriage father) \<and> (\<not> addedByBirth brother \<and> \<not> addedByMarriage brother)"
  shows "(addedByBirth child \<or> addedByMarriage child) \<and> (addedByBirth husband \<or> addedByMarriage husband) \<and> \<not> (addedByBirth father \<or> addedByMarriage father) \<and> \<not> (addedByBirth brother \<or> addedByMarriage brother)"
  using assms by blast

lemma an_effect_of_one_marriage_can_bar_another_unless_every_marriage_is_identified_with_its_producing_instance:
  fixes originating contemplated :: "'e"
    and compatibleWithAffinity :: "'e \<Rightarrow> bool"
  assumes "compatibleWithAffinity originating"
      "(\<forall> x y. compatibleWithAffinity x \<longrightarrow> compatibleWithAffinity y)"
  shows "compatibleWithAffinity contemplated"
  using assms by blast

lemma the_inheritance_argument_requires_treating_the_surviving_wife_as_an_item_of_the_estate:
  fixes wife :: "'e"
    and estateItem inheritable :: "'e \<Rightarrow> bool"
  assumes "estateItem wife"
      "(\<forall> x. estateItem x \<longrightarrow> inheritable x)"
  shows "inheritable wife"
  using assms by blast

lemma the_levitical_case_supplies_an_affinal_prohibition_without_a_blood_tie_to_the_woman:
  fixes fathersWife :: "'e"
    and affine prohibited :: "'e \<Rightarrow> bool"
  assumes "affine fathersWife"
      "prohibited fathersWife"
  shows "(\<exists> x. affine x \<and> prohibited x)"
  using assms by blast

lemma the_marriage_that_established_a_tie_and_a_subsequent_marriage_it_precludes_have_distinct_roles:
  fixes original proposed :: "'e"
    and producedTie obstructsNewFriendship weakensRestraint barred :: "'e \<Rightarrow> bool"
  assumes "producedTie original"
      "obstructsNewFriendship proposed \<and> weakensRestraint proposed"
      "(\<forall> x. obstructsNewFriendship x \<longrightarrow> weakensRestraint x \<longrightarrow> barred x)"
  shows "producedTie original \<and> barred proposed"
  using assms by blast

lemma the_one_flesh_ground_distinguishes_a_spouse_from_property_transmitted_at_death:
  fixes wife estate :: "'e"
    and oneFleshWithDeceased passesAsProperty :: "'e \<Rightarrow> bool"
  assumes "oneFleshWithDeceased wife"
      "passesAsProperty estate \<and> \<not> oneFleshWithDeceased estate"
      "(\<forall> x. oneFleshWithDeceased x \<longrightarrow> \<not> passesAsProperty x)"
  shows "\<not> passesAsProperty wife \<and> passesAsProperty estate"
  using assms by blast

lemma treating_every_proximity_as_intrinsically_measured_would_give_affinity_its_own_measure:
  fixes affinity :: "'e"
    and proximity hasIndependentDegrees :: "'e \<Rightarrow> bool"
  assumes "proximity affinity"
      "(\<forall> x. proximity x \<longrightarrow> hasIndependentDegrees x)"
  shows "hasIndependentDegrees affinity"
  using assms by blast

lemma the_historical_exclusion_of_a_child_from_a_second_union_proves_independent_degrees_only_if_no_other_ground_explains_that_exclusion:
  fixes child :: "'e"
    and prohibited independentlyAffinal :: "'e \<Rightarrow> bool"
  assumes "prohibited child"
      "(\<forall> x. prohibited x \<longrightarrow> independentlyAffinal x)"
  shows "independentlyAffinal child"
  using assms by blast

lemma if_an_affinal_degree_is_taken_from_the_associated_blood_degree_a_change_of_affinal_number_requires_a_change_in_the_underlying_measure:
  fixes first second :: "'e"
    and bloodDegree affineDegree :: "'e \<Rightarrow> nat"
  assumes "(\<forall> x. affineDegree x = bloodDegree x)"
      "affineDegree first \<noteq> affineDegree second"
  shows "bloodDegree first \<noteq> bloodDegree second"
  using assms by auto

lemma an_affines_degree_of_two_can_be_recovered_from_the_intermediate_blood_path:
  fixes relative :: "'e"
    and inheritedDegree pathDegree :: "'e \<Rightarrow> nat"
  assumes "pathDegree relative = 2"
      "(\<forall> x. inheritedDegree x = pathDegree x)"
  shows "inheritedDegree relative = 2"
  using assms by simp

lemma a_withdrawn_historical_public_honesty_rule_does_not_supply_an_inherent_first_kind_affinity:
  fixes childOfLaterUnion :: "'e"
    and earlierBar currentBar inherentFirstKind :: "'e \<Rightarrow> bool"
  assumes "earlierBar childOfLaterUnion"
      "\<not> currentBar childOfLaterUnion"
      "(\<forall> x. inherentFirstKind x \<longrightarrow> currentBar x)"
  shows "earlierBar childOfLaterUnion \<and> \<not> inherentFirstKind childOfLaterUnion"
  using assms by blast

end
