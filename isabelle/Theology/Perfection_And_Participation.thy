theory Perfection_And_Participation
  imports Aquinas_Perfection Matter_And_Subsistence
begin

lemma completeness_in_a_respect_supplies_the_ground_of_goodness:
  assumes "\<And>x. (\<forall>r. due x r \<longrightarrow> actual x r) \<Longrightarrow> perfect x" "\<And>x. perfect x \<Longrightarrow> good x"
  shows "\<forall>x. (\<forall>r. due x r \<longrightarrow> actual x r) \<longrightarrow> good x" using assms by blast

lemma unmade_actuality_can_satisfy_the_extended_sense_of_perfect:
  assumes unmade: "\<not> made g" and reception: "\<forall>f. due f \<longrightarrow> \<not> actual f \<longrightarrow> actualizable f"
    and pure: "\<forall>f. \<not> actualizable f"
  shows "(\<forall>f. due f \<longrightarrow> actual f) \<and> \<not> ((\<forall>f. due f \<longrightarrow> actual f) \<longrightarrow> made g)"
proof -
  have complete: "\<forall>f. due f \<longrightarrow> actual f" by (rule first_agent_lacks_no_due_actuality[OF reception pure])
  from complete unmade show ?thesis by blast
qed

lemma a_material_beginning_of_one_generation_need_not_be_absolutely_first:
  assumes "begins seed offspring" "actual parent" "prior parent seed"
  shows "begins seed offspring \<and> (\<exists>x. actual x \<and> prior x seed) \<and> \<not> (\<forall>x y. begins x y \<longrightarrow> \<not> (\<exists>z. prior z x))"
  using assms by blast

lemma universal_scope_of_being_does_not_reverse_reception:
  assumes "receives form esse" "\<And>x y. receives x y \<Longrightarrow> \<not> receives y x" "\<And>x. receives x esse \<Longrightarrow> actual x"
  shows "actual form \<and> \<not> receives esse form" using assms by blast

lemma the_fathers_perfection_is_presupposed_by_the_matthean_comparison:
  assumes "proposed hearer father" "\<And>a b. proposed a b \<Longrightarrow> perfect b"
  shows "perfect father" using assms by blast

lemma a_material_and_an_efficient_principle_admit_opposite_orders_of_perfection:
  assumes "\<exists>f. due material f \<and> \<not> actual material f" "\<And>f. due efficient f \<Longrightarrow> actual efficient f"
  shows "material \<noteq> efficient \<and> \<not> (\<forall>f. due material f \<longrightarrow> actual material f)" using assms by blast

lemma one_causal_power_can_account_for_opposed_determinations_in_distinct_effects:
  "\<exists>(acts :: unit \<Rightarrow> bool \<Rightarrow> bool) (realizes :: bool \<Rightarrow> bool \<Rightarrow> bool).
    (\<forall>q. \<exists>x. acts () x \<and> realizes x q) \<and> (\<forall>x. \<not> (realizes x True \<and> realizes x False))"
  by (rule exI[of _ "\<lambda>_ _. True"], rule exI[of _ "(=)"]) simp

lemma dionysian_precontainment_supplies_every_communicated_perfection:
  assumes "\<And>x f. has x f \<Longrightarrow> precontains g f" "\<And>f. precontains g f \<Longrightarrow> eminent g f"
  shows "\<forall>f. (\<exists>x. has x f) \<longrightarrow> eminent g f" using assms by blast

lemma the_perfections_of_effects_preexist_eminently_in_a_nongeneric_first_cause:
  assumes "\<And>x. creature x \<Longrightarrow> causes g x"
    "\<And>a x f. causes a x \<Longrightarrow> has x f \<Longrightarrow> same_mode a f \<and> shares_order a x \<or> eminent a f"
    "\<And>x. creature x \<Longrightarrow> \<not> shares_order g x"
  shows "\<forall>x f. creature x \<longrightarrow> has x f \<longrightarrow> eminent g f" using assms by blast

lemma subsistent_being_excludes_the_restriction_of_a_perfection_by_a_receiver:
  assumes act: "essence \<noteq> being \<Longrightarrow> receptive essence" and potency: "\<And>x. receptive x \<Longrightarrow> potential x"
    and pure: "\<not> potential essence" and limitation: "\<And>f. belongs f \<Longrightarrow> \<not> has f \<Longrightarrow> essence \<noteq> being"
  shows "\<forall>f. belongs f \<longrightarrow> has f"
proof -
  have identity: "essence = being"
    by (rule pure_act_excludes_an_essence_receptive_of_a_distinct_act_of_being[where receptive=receptive and potential=potential])
       (use act potency pure in auto)
  from identity limitation show ?thesis by blast
qed

lemma nested_created_perfections_do_not_exhaust_the_perfection_of_subsistent_being:
  assumes "exists_as bare" "\<not> living bare" "\<And>x. wise x \<Longrightarrow> living x" "\<And>x. living x \<Longrightarrow> exists_as x"
    "\<And>f. belongs f \<Longrightarrow> has g f" "belongs life \<and> belongs wisdom"
  shows "(\<forall>x. wise x \<longrightarrow> exists_as x) \<and> \<not> (\<forall>x. exists_as x \<longrightarrow> living x) \<and> has g life \<and> has g wisdom"
  using assms by blast

lemma the_transition_from_capacity_to_act_requires_an_already_actual_principle:
  assumes "transition s" "\<And>x. transition x \<Longrightarrow> \<exists>a. actual a \<and> actualizes a x"
    "\<And>a x. actualizes a x \<Longrightarrow> prior a x"
  shows "\<exists>a. actual a \<and> prior a s" using assms by blast

lemma passive_capacity_and_productive_power_can_precede_the_same_effect_differently:
  assumes "receives m e" "\<not> actual m" "produces a e" "\<And>x y. produces x y \<Longrightarrow> capable x \<and> actual x"
  shows "(\<exists>x. receives x e \<and> \<not> actual x) \<and> (\<exists>x. produces x e \<and> capable x \<and> actual x) \<and> m \<noteq> a" using assms by blast

lemma the_priority_of_formal_accounts_and_the_rank_of_recipients_can_run_in_opposite_directions:
  assumes "presupposes wisdom life \<and> presupposes life being" "richer wise living \<and> richer living bare"
    "\<And>x y z. presupposes x y \<Longrightarrow> presupposes y z \<Longrightarrow> presupposes x z"
    "\<And>x y z. richer x y \<Longrightarrow> richer y z \<Longrightarrow> richer x z"
  shows "presupposes wisdom being \<and> richer wise bare" using assms by blast

end
