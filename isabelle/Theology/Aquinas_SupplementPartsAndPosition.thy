theory Aquinas_SupplementPartsAndPosition
  imports Aquinas_SupplementIndividuationAndReturn
begin

lemma correspondence_of_an_organ_with_a_faculty_would_fix_its_original_material_only_if_that_correspondence_determines_its_material_token:
  fixes earlier restored :: "'e"
    and organRole stuff :: "'e \<Rightarrow> nat"
  assumes "organRole earlier = organRole restored"
      "(\<forall> x y. organRole x = organRole y \<longrightarrow> stuff x = stuff y)"
  shows "stuff earlier = stuff restored"
  using assms by blast

lemma a_change_of_position_entails_a_different_whole_only_under_both_a_position_sensitive_part_criterion_and_an_essential_part_criterion:
  fixes first second :: "'e"
    and wholeId partId position :: "'e \<Rightarrow> nat"
  assumes "position first \<noteq> position second"
      "(\<forall> x y. wholeId x = wholeId y \<longrightarrow> partId x = partId y)"
      "(\<forall> x y. partId x = partId y \<longrightarrow> position x = position y)"
  shows "wholeId first \<noteq> wholeId second"
  using assms by blast

lemma giving_a_reward_to_each_part_that_served_an_act_needs_an_additional_rule_distributing_reward_to_instruments:
  fixes hand person deed :: "'e"
    and serves earns :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "serves hand deed \<and> earns person deed"
      "(\<forall> p w. serves p w \<longrightarrow> earns p w)"
  shows "earns hand deed \<and> earns person deed"
  using assms by blast

lemma an_artefact_reassembled_from_the_same_material_can_change_positions_without_changing_its_material_identity:
  fixes old new :: "'e"
    and material placement :: "'e \<Rightarrow> nat"
  assumes "material old = material new \<and> placement old \<noteq> placement new"
  shows "\<not> ((\<forall> x y. material x = material y \<longrightarrow> placement x = placement y))"
  using assms by blast

lemma calling_position_an_accident_excludes_an_unrestricted_identity_test_in_terms_of_position:
  fixes old new :: "'e"
    and substance place :: "'e \<Rightarrow> nat"
  assumes "substance old = substance new \<and> place old \<noteq> place new"
  shows "\<not> ((\<forall> x y. place x \<noteq> place y \<longrightarrow> substance x \<noteq> substance y))"
  using assms by blast

lemma a_permutation_inside_a_homogeneous_class_preserves_every_part_kind_without_requiring_every_position_to_be_fixed:
 fixes kind :: "'p \<Rightarrow> 'k" and swap :: "'p \<Rightarrow> 'p"
 assumes involution: "\<And>p. swap (swap p) = p" and within: "\<And>p. kind (swap p) = kind p"
    and moves: "\<exists>p. swap p \<noteq> p"
 shows "(\<forall>p. \<exists>q. swap q = p \<and> kind q = kind p) \<and> \<not> (\<forall>p. swap p = p)"
proof
 show "\<forall>p. \<exists>q. swap q = p \<and> kind q = kind p"
 proof
   fix p
   show "\<exists>q. swap q = p \<and> kind q = kind p" using involution[of p] within[of p] by blast
 qed
 from moves show "\<not> (\<forall>p. swap p = p)" by blast
qed

lemma transferring_essential_material_across_part_kinds_can_break_the_wholes_identity_under_the_essential_part_criterion:
  fixes before after :: "'e"
    and wholeId essentialPartKind :: "'e \<Rightarrow> nat"
  assumes "essentialPartKind before \<noteq> essentialPartKind after"
      "(\<forall> x y. wholeId x = wholeId y \<longrightarrow> essentialPartKind x = essentialPartKind y)"
  shows "wholeId before \<noteq> wholeId after"
  using assms by blast

lemma a_rule_for_anatomically_distinct_organs_need_not_apply_to_every_homogeneous_bodily_portion:
  fixes eye tissue :: "'e"
    and organicPart homogeneous :: "'e \<Rightarrow> bool"
  assumes "organicPart eye \<and> \<not> organicPart tissue"
      "homogeneous tissue"
  shows "((\<exists> x. organicPart x)) \<and> \<not> ((\<forall> x. homogeneous x \<longrightarrow> organicPart x))"
  using assms by blast

lemma reward_can_be_assigned_to_the_whole_agent_without_being_assigned_separately_to_each_member_that_serves:
  fixes person organ :: "'e"
    and served principalAgent receives :: "'e \<Rightarrow> bool"
  assumes "principalAgent person \<and> served organ"
      "\<not> principalAgent organ"
      "(\<forall> x. receives x \<longleftrightarrow> principalAgent x)"
  shows "receives person \<and> \<not> receives organ"
  using assms by blast

end
