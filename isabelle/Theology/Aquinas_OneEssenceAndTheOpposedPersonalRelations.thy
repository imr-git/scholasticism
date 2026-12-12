theory Aquinas_OneEssenceAndTheOpposedPersonalRelations
  imports Aquinas_UnrequitedGivingAndTheFirstGift
begin

lemma a_one_to_one_correspondence_of_subsisting_subjects_and_natures_would_preclude_three_in_one_essence:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'kind"
  assumes "nature father = nature son"
    "father \<noteq> son"
  shows "\<not> (\<forall> p q. nature p = nature q \<longrightarrow> p = q) \<and> (\<exists> p q. p \<noteq> q \<and> nature p = nature q)"
  using assms by blast

lemma opposed_predications_would_establish_a_difference_of_reality_if_every_predicate_transferred_across_the_same_reality:
  fixes person essence :: "'kind"
    and reality :: "'kind \<Rightarrow> 'kind"
    and distinguished :: "'kind \<Rightarrow> bool"
  assumes "distinguished person \<and> \<not> distinguished essence"
    "\<forall> x y. reality x = reality y \<longrightarrow> distinguished x \<longrightarrow> distinguished y"
  shows "reality person \<noteq> reality essence \<and> person \<noteq> essence"
  using a_difference_of_predication_in_augustine_would_separate_realities_if_each_reality_had_only_one_mode[where fatherhood=person and essence=essence and reality=reality and saidRelatively=distinguished, OF assms] by metis

lemma the_inference_from_hypostasis_to_a_distinct_underlying_subject_requires_real_subjection:
  fixes person essence :: "'kind"
    and underlies :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "underlies person essence"
    "\<forall> x. \<not> underlies x x"
  shows "person \<noteq> essence"
  using assms by metis

lemma augustines_person_of_the_father_is_the_father_himself_considered_in_his_being:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'kind"
    and personal :: "'kind \<Rightarrow> bool"
    and paternal :: "'person \<Rightarrow> bool"
  assumes "nature father = nature son"
    "personal (nature father)"
    "paternal father"
    "\<not> paternal son"
  shows "personal (nature son) \<and> \<not> (\<forall> x. personal (nature x) \<longrightarrow> paternal x)"
  using augustines_absolute_use_of_person_carries_a_common_predicate_without_carrying_fatherhood_to_the_son[where father=father and son=son and nature=nature and personal=personal and paternal=paternal, OF assms] by blast

lemma taking_the_subsisting_person_as_intrinsic_excludes_an_additional_act_of_being_beside_the_divine_essence:
  fixes person essence :: "'kind"
    and intrinsic :: "'kind \<Rightarrow> bool"
    and reality account :: "'kind \<Rightarrow> 'kind"
    and mentionsOpposite :: "'kind \<Rightarrow> bool"
  assumes "intrinsic person"
    "\<forall> r. intrinsic r \<longrightarrow> reality r = reality essence"
    "mentionsOpposite (account person)"
    "\<not> mentionsOpposite (account essence)"
  shows "(reality person = reality essence \<and> account person \<noteq> account essence) \<and> person \<noteq> essence"
  using simplicity_removes_an_additional_act_of_being_without_removing_the_reference_to_an_opposite[where rel=person and essence=essence and intrinsic=intrinsic and reality=reality and account=account and mentionsOpposite=mentionsOpposite, OF assms] by metis

lemma a_merely_external_comparison_cannot_supply_the_intrinsic_subsistence_of_a_divine_person:
  fixes fatherhood :: "'kind"
    and external refers subsists :: "'kind \<Rightarrow> bool"
  assumes "subsists fatherhood \<and> refers fatherhood"
    "\<forall> r. external r \<longrightarrow> \<not> subsists r"
  shows "\<not> external fatherhood \<and> \<not> (\<forall> r. refers r \<longrightarrow> external r)"
  using assms by blast

lemma opposed_personal_bearers_can_be_distinguished_while_their_essence_is_numerically_one:
  fixes father son :: "'person"
    and essence :: "'person \<Rightarrow> 'kind"
    and opposed :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and subsists personal :: "'person \<Rightarrow> bool"
  assumes "opposed father son"
    "\<forall> p. \<not> opposed p p"
    "essence father = essence son"
    "subsists father \<and> subsists son"
    "\<forall> p. subsists p \<longrightarrow> personal p"
  shows "(\<exists> p q. personal p \<and> personal q \<and> p \<noteq> q \<and> essence p = essence q) \<and> \<not> (\<forall> p q. personal p \<longrightarrow> personal q \<longrightarrow> p \<noteq> q \<longrightarrow> essence p \<noteq> essence q)"
  using the_opposition_of_two_subsistent_relations_supplies_distinct_personal_subjects_with_the_same_essence[where father=father and son=son and essence=essence and opposed=opposed and subsistentRelation=subsists and personal=personal, OF assms] by blast

lemma a_distinction_by_a_subsisting_relation_is_unavailable_where_created_relations_are_non_subsistent:
  fixes human divine :: "'kind"
    and subsisting groundsPersonalDifference :: "'kind \<Rightarrow> bool"
  assumes "\<not> subsisting human"
    "subsisting divine \<and> groundsPersonalDifference divine"
    "\<forall> x. groundsPersonalDifference x \<longrightarrow> subsisting x"
  shows "\<not> groundsPersonalDifference human \<and> \<not> (\<forall> x. \<not> groundsPersonalDifference x)"
  using assms by blast

lemma a_difference_of_conceptual_reference_can_preserve_opposed_predications_about_one_reality:
  fixes person essence :: "'kind"
    and reality :: "'kind \<Rightarrow> 'kind"
    and distinguished :: "'kind \<Rightarrow> bool"
  assumes "reality person = reality essence"
    "distinguished person"
    "\<not> distinguished essence"
  shows "person \<noteq> essence \<and> \<not> (\<forall> a b. reality a = reality b \<longrightarrow> distinguished a \<longrightarrow> distinguished b)"
  using assms by metis

lemma borrowing_the_name_suppositum_from_material_individuation_does_not_impose_a_material_substrate_in_god:
  fixes material divine :: "'kind"
    and hypostasis hasMatter :: "'kind \<Rightarrow> bool"
  assumes "hypostasis material \<and> hasMatter material"
    "hypostasis divine"
    "\<not> hasMatter divine"
  shows "material \<noteq> divine \<and> \<not> (\<forall> x. hypostasis x \<longrightarrow> hasMatter x)"
  using assms by metis

end
