theory Aquinas_PersistenceAcquisitionAndChange
  imports Aquinas_ModesOfPresenceAndUbiquity
begin

lemma an_atemporal_operation_would_still_be_change_on_the_objectors_unrestricted_definition:
  fixes act :: "'kind"
    and selfMotion strictChange temporal :: "'kind \<Rightarrow> bool"
  assumes "selfMotion act \<and> \<not> temporal act"
    "\<forall> k. selfMotion k \<longrightarrow> strictChange k"
  shows "\<exists> k. strictChange k \<and> \<not> temporal k"
  using assms by auto

lemma identity_with_wisdom_transmits_mobility_only_in_the_sense_in_which_wisdom_is_called_mobile:
  fixes god wisdom :: "'kind"
    and mobile :: "'kind \<Rightarrow> bool"
  assumes "mobile wisdom"
    "god = wisdom"
  shows "mobile god"
  using assms by auto

lemma a_literal_reading_of_drawing_near_would_imply_a_change_in_the_one_who_approaches:
  fixes humanApproach divineApproach localMotion :: "bool"
  assumes "humanApproach \<longrightarrow> divineApproach"
    "humanApproach"
    "divineApproach \<longrightarrow> localMotion"
  shows "divineApproach \<and> localMotion"
  using assms by auto

lemma the_testimony_of_malachi_excludes_every_instance_of_proper_divine_change:
  fixes properChange occurs :: "'kind \<Rightarrow> bool"
  assumes "\<not> (\<exists> k. properChange k \<and> occurs k)"
  shows "\<forall> k. occurs k \<longrightarrow> \<not> properChange k"
  using assms by auto

lemma a_persistent_subject_and_a_changed_determination_require_distinguishable_respects:
  fixes substance color :: "'kind"
    and retained :: "'kind \<Rightarrow> bool"
    and change composite :: "bool"
  assumes "change \<longrightarrow> retained substance \<and> \<not> retained color"
    "change \<longrightarrow> substance \<noteq> color \<longrightarrow> composite"
    "\<not> composite"
  shows "\<not> change"
  using assms by auto

lemma fullness_of_perfection_excludes_every_acquisition_of_a_previously_lacking_act:
  fixes present acquires :: "'kind \<Rightarrow> bool"
    and change :: "bool"
  assumes "change \<longrightarrow> (\<exists> k. acquires k \<and> \<not> present k)"
    "\<forall> k. present k"
  shows "\<not> change"
  using assms by auto

lemma calling_understanding_an_operation_does_not_introduce_an_unactualized_perfection:
  fixes act :: "'kind"
    and operating changed unrealized :: "'kind \<Rightarrow> bool"
  assumes "operating act"
    "\<forall> k. changed k \<longrightarrow> unrealized k"
    "\<forall> k. \<not> unrealized k"
  shows "operating act \<and> \<not> (\<exists> k. changed k)"
  using pure_act_excludes_every_change[where changes=changed and unrealized=unrealized, OF assms(2,3)] assms by blast

lemma graded_communication_of_a_likeness_is_compatible_with_one_unchanged_source:
  fixes higher lower :: "'kind"
    and share :: "'kind \<Rightarrow> nat"
    and sourceBefore sourceAfter :: "nat"
  assumes "share lower < share higher"
    "sourceBefore = sourceAfter"
  shows "share lower \<noteq> share higher \<and> sourceBefore = sourceAfter"
  using assms by auto

lemma a_change_in_reception_is_enough_for_the_metaphor_of_divine_approach:
  fixes before after :: "'kind"
    and receives :: "'kind \<Rightarrow> bool"
    and sourceAt :: "'kind \<Rightarrow> nat"
  assumes "\<not> receives before"
    "receives after"
    "sourceAt before = sourceAt after"
  shows "before \<noteq> after \<and> sourceAt before = sourceAt after"
  using assms by auto

lemma matter_as_a_condition_of_all_mutability_would_make_an_immaterial_creature_completely_stable:
  fixes spirit :: "'kind"
    and created material mutable :: "'kind \<Rightarrow> bool"
  assumes "created spirit \<and> \<not> material spirit"
    "\<forall> k. mutable k \<longrightarrow> material k"
  shows "\<exists> k. created k \<and> \<not> mutable k"
  using assms by auto

lemma attainment_of_the_final_end_excludes_all_motion_only_if_every_motion_seeks_that_unattained_end:
  fixes blessed :: "'kind"
    and attained moving :: "'kind \<Rightarrow> bool"
  assumes "attained blessed"
    "\<forall> k. moving k \<longrightarrow> \<not> attained k"
  shows "\<not> moving blessed"
  using assms by auto

lemma the_invariable_form_is_a_created_counterexample_if_the_predicate_is_taken_without_qualification:
  fixes form :: "'kind"
    and created varies mutable :: "'kind \<Rightarrow> bool"
  assumes "created form \<and> \<not> varies form"
    "\<forall> k. mutable k \<longrightarrow> varies k"
  shows "\<exists> k. created k \<and> \<not> mutable k"
  using assms by auto

lemma augustines_creation_from_nothing_excludes_the_creature_from_the_class_of_absolutely_immutable_beings:
  fixes god :: "'kind"
    and fromNothing mutable :: "'kind \<Rightarrow> bool"
  assumes "\<forall> k. k \<noteq> god \<longrightarrow> fromNothing k"
    "\<forall> k. fromNothing k \<longrightarrow> mutable k"
  shows "\<forall> k. \<not> mutable k \<longrightarrow> k = god"
  using assms by auto

lemma susceptibility_to_a_missing_determination_distinguishes_the_kinds_of_bodily_change:
  fixes earth heaven :: "'kind"
    and losesForm movesPlace :: "'kind \<Rightarrow> bool"
  assumes "losesForm earth"
    "\<not> losesForm heaven \<and> movesPlace heaven"
  shows "(\<exists> k. losesForm k) \<and> \<not> (\<forall> k. movesPlace k \<longrightarrow> losesForm k)"
  using assms by auto

lemma finite_angelic_power_leaves_room_for_a_new_application_without_natural_corruption:
  fixes wayfarer :: "'kind"
    and persists canChoose actsEarlier actsLater :: "'kind \<Rightarrow> bool"
  assumes "persists wayfarer"
    "canChoose wayfarer"
    "\<not> actsEarlier wayfarer \<and> actsLater wayfarer"
  shows "\<exists> k. persists k \<and> canChoose k \<and> \<not> actsEarlier k \<and> actsLater k"
  using assms by auto

lemma a_material_condition_on_intrinsic_change_leaves_external_dependence_open:
  fixes spirit :: "'kind"
    and intrinsic depends :: "'kind \<Rightarrow> bool"
  assumes "\<not> intrinsic spirit"
    "depends spirit"
  shows "\<not> (\<forall> k. depends k \<longrightarrow> intrinsic k)"
  using assms by auto

lemma confirmation_of_the_angelic_will_leaves_change_of_place_open:
  fixes angel :: "'kind"
    and stableBeing fixedChoice changesPlace :: "'kind \<Rightarrow> bool"
  assumes "stableBeing angel"
    "fixedChoice angel"
    "changesPlace angel"
  shows "(stableBeing angel \<and> fixedChoice angel) \<and> \<not> (\<forall> k. fixedChoice k \<longrightarrow> \<not> changesPlace k)"
  using assms by auto

lemma one_subject_can_change_its_form_without_the_form_being_a_subject_of_alteration:
  fixes form subject :: "'kind"
    and earlier later :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and subjectOfVariation :: "'kind \<Rightarrow> bool"
  assumes "earlier subject form"
    "\<not> later subject form"
    "\<not> subjectOfVariation form"
  shows "(\<exists> k. earlier k form \<and> \<not> later k form) \<and> \<not> subjectOfVariation form"
  using assms by auto

end
