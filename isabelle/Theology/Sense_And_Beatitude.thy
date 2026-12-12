theory Sense_And_Beatitude
  imports Exercise_And_Continuity Aquinas_HumanKnowledge
begin

lemma an_embodied_act_of_contemplation_has_a_sensory_prerequisite_through_its_image:
  fixes mind :: "'e" and nature :: "'f" and understands particular turns_to_image sensed :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes exercised: "understands mind nature" and embodied: "\<forall>x f. understands x f \<longrightarrow> particular x f"
    and access: "\<forall>x f. particular x f \<longrightarrow> turns_to_image x f" and origin: "\<And>x f. turns_to_image x f \<Longrightarrow> sensed x f"
  shows "turns_to_image mind nature \<and> sensed mind nature"
proof -
  have img: "turns_to_image mind nature"
    by (rule embodied_understanding_requires_a_return_to_phantasms[where mind=mind and nature=nature and
      understands=understands and considersInParticular=particular and turnsToImage=turns_to_image, OF exercised embodied access])
  show ?thesis by (rule conjI[OF img origin[OF img]])
qed

lemma sufficiency_through_a_common_source_does_not_require_possessing_each_good:
  fixes particular supported possessed needed :: "'g \<Rightarrow> bool" and missing :: "'g"
  assumes "\<And>g. particular g \<Longrightarrow> supported g" "particular missing" "\<not> possessed missing" "\<And>g. needed g \<Longrightarrow> possessed g"
  shows "(\<forall>g. particular g \<longrightarrow> supported g) \<and> \<not> (\<forall>g. particular g \<longrightarrow> possessed g) \<and> \<not> needed missing" using assms by blast

lemma sensory_and_intellectual_perfection_can_follow_opposite_orders_in_the_two_states:
  fixes sensation contemplation :: "'a" and prepares overflows_to :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "prepares sensation contemplation" "overflows_to contemplation sensation" "\<And>a b. overflows_to a b \<Longrightarrow> \<not> overflows_to b a"
  shows "prepares sensation contemplation \<and> overflows_to contemplation sensation \<and> \<not> overflows_to sensation contemplation" using assms by blast

lemma a_sensing_animal_is_a_counterexample_to_sufficiency_of_sensation:
  fixes animal :: "'p" and senses happy :: "'p \<Rightarrow> bool"
  assumes "senses animal" "\<not> happy animal"
  shows "\<not> (\<forall>p. senses p \<longrightarrow> happy p)" using assms by blast

lemma the_range_of_sensation_and_the_exclusion_of_bodily_ends_both_limit_its_role:
  fixes a :: "'a" and god :: "'g" and sense essential :: "'a \<Rightarrow> bool" and corporeal ultimate :: "'g \<Rightarrow> bool"
    and reaches :: "'a \<Rightarrow> 'g \<Rightarrow> bool"
  assumes sensory: "sense a" and range_rule: "\<forall>b g. sense b \<longrightarrow> reaches b g \<longrightarrow> corporeal g"
    and union_rule: "\<forall>b. essential b \<longrightarrow> reaches b god" and divine: "\<not> corporeal god"
    and limit: "\<And>g. corporeal g \<Longrightarrow> \<not> ultimate g"
  shows "\<not> essential a \<and> (\<forall>g. reaches a g \<longrightarrow> \<not> ultimate g)"
proof
  show "\<not> essential a" by (rule sensation_cannot_unite_to_uncreated_good[where sense=sense and essential=essential and
    corporeal=corporeal and reaches=reaches and god=god and a=a, OF range_rule union_rule divine sensory])
  show "\<forall>g. reaches a g \<longrightarrow> \<not> ultimate g" using sensory range_rule limit by blast
qed

lemma bodily_perfection_at_the_resurrection_can_be_a_consequence_of_union:
  fixes risen united sensory_perfection depends_on_sense :: "'p \<Rightarrow> bool" and person :: "'p"
  assumes "risen person" "united person" "\<And>p. risen p \<Longrightarrow> united p \<Longrightarrow> sensory_perfection p"
    "\<And>p. risen p \<Longrightarrow> united p \<Longrightarrow> \<not> depends_on_sense p"
  shows "sensory_perfection person \<and> \<not> depends_on_sense person \<and> \<not> (\<forall>p. sensory_perfection p \<longrightarrow> depends_on_sense p)" using assms by blast

end
