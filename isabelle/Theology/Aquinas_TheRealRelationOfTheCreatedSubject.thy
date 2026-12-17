theory Aquinas_TheRealRelationOfTheCreatedSubject
  imports Aquinas_AnEffectWithoutASubjectInTransition
begin

lemma the_active_and_passive_uses_force_symmetry_only_if_a_temporal_feature_must_be_real_in_both_subjects:
  fixes creator creature :: "'kind"
    and realNewFeature :: "'kind \<Rightarrow> bool"
  assumes "\<not> realNewFeature creator"
    "realNewFeature creature \<longrightarrow> realNewFeature creator"
  shows "\<not> realNewFeature creature \<and> \<not> (realNewFeature creator \<or> realNewFeature creature)"
  using assms by blast

lemma a_new_creation_for_every_created_relation_generates_a_sequence_with_no_last_member:
  fixes relationAt :: "nat \<Rightarrow> 'kind"
    and needsFurther :: "'kind \<Rightarrow> bool"
    and reached :: "nat \<Rightarrow> bool"
  assumes "\<forall> n. reached n \<longrightarrow> needsFurther (relationAt n)"
    "\<forall> n. needsFurther (relationAt n) \<longrightarrow> reached (n+1)"
    "reached 0"
  shows "(\<forall> n. reached n \<and> needsFurther (relationAt n)) \<and> \<not> (\<exists> n. reached n \<and> \<not> reached (n+1))"
  using reifying_every_opposition_as_a_further_relation_precludes_a_last_level_of_mediation[where relationAt=relationAt and needsFurther=needsFurther and groundedAt=reached, OF assms] assms by blast

lemma subject_and_terminus_cannot_have_opposite_priorities_in_the_same_order:
  fixes creature creation :: "'kind"
    and precedes :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "precedes creature creation"
    "\<forall> x y. precedes x y \<longrightarrow> \<not> precedes y x"
  shows "\<not> precedes creation creature \<and> \<not> (precedes creature creation \<and> precedes creation creature)"
  using assms by blast

lemma the_greater_scope_of_producing_a_whole_substance_supports_the_contrary_only_under_a_preservation_premise:
  fixes generation creation :: "'kind"
    and scope :: "'kind \<Rightarrow> nat"
    and realInProduct :: "'kind \<Rightarrow> bool"
  assumes "realInProduct generation"
    "scope generation < scope creation"
    "\<forall> a b. realInProduct a \<longrightarrow> scope a < scope b \<longrightarrow> realInProduct b"
  shows "(realInProduct generation \<and> realInProduct creation) \<and> generation \<noteq> creation"
  using assms by (metis less_irrefl)

lemma removing_the_change_while_retaining_the_creatures_reference_to_its_source_leaves_real_dependence:
  fixes creation :: "'kind"
    and creature god :: "'person"
    and change dependence requiresSubject :: "'kind \<Rightarrow> bool"
    and realRelation :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "change creation \<or> dependence creation"
    "\<forall> x. change x \<longrightarrow> requiresSubject x"
    "\<not> requiresSubject creation"
    "dependence creation \<longrightarrow> realRelation creature god"
  shows "(realRelation creature god \<and> dependence creation) \<and> \<not> change creation"
  using creation_as_a_real_relation_in_the_creature[where creation=creation and change=change and dependence=dependence and presupposesSubject=requiresSubject, OF assms(1,2,3)] assms(4) by blast

lemma the_real_dependence_of_the_creature_makes_the_creator_title_true_without_a_divine_accident:
  fixes creature god :: "'person"
    and depends namedRelativeTo :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and acquiredAccident :: "'person \<Rightarrow> bool"
  assumes "depends creature god"
    "\<forall> x y. depends x y \<longrightarrow> namedRelativeTo y x"
    "\<not> acquiredAccident god"
  shows "(depends creature god \<and> namedRelativeTo god creature) \<and> \<not> (\<forall> x y. namedRelativeTo x y \<longrightarrow> acquiredAccident x)"
  using a_real_relation_in_the_creature_can_ground_the_converse_description_of_god[where creature=creature and god=god and depends=depends and namedRelativeTo=namedRelativeTo and acquiredAccident=acquiredAccident, OF assms] assms(1) by blast

lemma a_relation_can_refer_to_its_object_through_its_own_directedness:
  fixes dependence :: "'kind"
    and god :: "'person"
    and refers :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and requiresFurtherFor :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and byOwnAccount :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "byOwnAccount dependence god"
    "\<forall> r p. byOwnAccount r p \<longrightarrow> refers r p"
    "\<forall> r p. byOwnAccount r p \<longrightarrow> \<not> requiresFurtherFor r p"
  shows "(refers dependence god \<and> \<not> requiresFurtherFor dependence god) \<and> \<not> (\<forall> r p. refers r p \<longrightarrow> requiresFurtherFor r p)"
  using assms by blast

lemma the_creature_can_be_subject_of_dependence_and_terminus_of_production_under_different_orders:
  fixes subject relation source :: "'kind"
    and supports priorInCausation priorInInherence :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "supports subject relation"
    "\<forall> s r. supports s r \<longrightarrow> priorInInherence s r"
    "\<forall> x y. priorInInherence x y \<longrightarrow> \<not> priorInInherence y x"
    "priorInCausation source subject"
  shows "(priorInInherence subject relation \<and> priorInCausation source subject) \<and> \<not> priorInInherence relation subject"
  using assms by blast

lemma persistent_dependence_after_an_initial_gift_does_not_repeat_its_beginning:
  fixes initial later :: "'kind"
    and depends begins newlyCreated :: "'kind \<Rightarrow> bool"
  assumes "(depends initial \<and> begins initial) \<and> (depends later \<and> \<not> begins later)"
    "\<forall> t. newlyCreated t \<longleftrightarrow> depends t \<and> begins t"
  shows "(newlyCreated initial \<and> depends later \<and> \<not> newlyCreated later) \<and> \<not> (\<forall> t. depends t \<longrightarrow> newlyCreated t)"
  using assms by blast

end
