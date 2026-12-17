theory Aquinas_ActingReceivingAndExecutingAnIntention
  imports Aquinas_ErasureAndTheKnowledgeOfDatedEvents
begin

lemma the_symmetry_with_prime_matter_excludes_every_power_only_if_every_power_is_receptive:
  fixes god matter :: "'kind"
    and actual receptive powerful :: "'kind \<Rightarrow> bool"
  assumes "receptive matter \<and> \<not> actual matter"
    "actual god \<and> \<not> receptive god"
    "\<forall> x. powerful x \<longrightarrow> receptive x"
  shows "god \<noteq> matter \<and> \<not> powerful god"
  using assms by auto

lemma a_strictly_better_actualization_of_every_power_would_exclude_any_power_identical_with_the_highest_good:
  fixes god :: "'kind"
    and divinePower :: "'kind \<Rightarrow> bool"
    and operation :: "'kind \<Rightarrow> 'kind"
    and better :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> p. divinePower p \<longrightarrow> p = god"
    "\<forall> p. divinePower p \<longrightarrow> better (operation p) p"
    "\<forall> x. \<not> better x god"
  shows "\<not> (\<exists> p. divinePower p)"
  using assms by auto

lemma a_real_origin_of_the_immanent_operation_would_be_a_real_origin_of_the_unoriginated_essence:
  fixes operation essence :: "'kind"
    and principleOf :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and divinePower :: "'kind \<Rightarrow> bool"
  assumes "operation = essence"
    "\<forall> p. \<not> principleOf p essence"
    "\<forall> p. divinePower p \<longrightarrow> principleOf p operation"
  shows "\<not> (\<exists> p. divinePower p)"
  using assms by auto

lemma joint_direction_and_command_leave_no_unassigned_effect_from_which_to_infer_an_additional_principle:
  fixes effect directed commanded unexplained :: "'kind \<Rightarrow> bool"
  assumes "\<forall> e. effect e \<longrightarrow> directed e"
    "\<forall> e. effect e \<longrightarrow> commanded e"
    "\<forall> e. unexplained e \<longrightarrow> \<not> (directed e \<and> commanded e)"
  shows "\<not> (\<exists> e. effect e \<and> unexplained e)"
  using assms by auto

lemma the_psalms_address_supplies_a_counterexample_to_denial_of_all_divine_power:
  fixes god lord :: "'kind"
    and mighty faithful :: "'kind \<Rightarrow> bool"
  assumes "lord = god"
    "mighty lord \<and> faithful lord"
  shows "(mighty god \<and> faithful god) \<and> \<not> (\<forall> x. x = god \<longrightarrow> \<not> mighty x)"
  using assms by auto

lemma a_perfection_in_act_can_be_imparted_while_no_perfection_is_open_to_passive_acquisition:
  fixes god :: "'person"
    and perfection :: "'kind"
    and actual imparts receives lacks :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "actual god perfection"
    "\<forall> x f. actual x f \<longrightarrow> imparts x f"
    "\<forall> x f. receives x f \<longrightarrow> lacks x f"
    "\<forall> f. \<not> lacks god f"
  shows "imparts god perfection \<and> (\<forall> f. \<not> receives god f)"
  proof -
  have nr: "\<forall> f. \<not> receives god f" using assms(3,4) by blast
  have facts: "\<forall> f. actual god f \<longrightarrow> imparts god f \<and> \<not> receives god f" by (rule active_power_and_absence_of_passive_potency[where god=god and actual=actual and impartible=imparts and passiveCapacity=receives, OF assms(2) nr])
  then show ?thesis using nr assms(1) by blast
qed

lemma one_physician_can_heal_himself_under_two_roles_without_identifying_activity_and_receptivity:
  fixes doctor :: "'person"
    and asPhysician asPatient :: "'kind"
    and wearer :: "'kind \<Rightarrow> 'person"
    and heals :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "asPhysician \<noteq> asPatient"
    "wearer asPhysician = doctor \<and> wearer asPatient = doctor"
    "heals asPhysician asPatient"
  shows "(\<exists> r s. heals r s \<and> wearer r = wearer s \<and> r \<noteq> s) \<and> \<not> (\<forall> r s. wearer r = wearer s \<longrightarrow> r = s)"
  using assms by metis

lemma a_counterinstance_from_an_active_principle_invalidates_the_exhaustive_receptive_reading_of_power:
  fixes god :: "'person"
    and perfection :: "'kind"
    and actual imparts receives lacks :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "actual god perfection"
    "\<forall> x f. actual x f \<longrightarrow> imparts x f"
    "\<forall> x f. receives x f \<longrightarrow> lacks x f"
    "\<forall> f. \<not> lacks god f"
  shows "\<not> (\<forall> f. imparts god f \<longrightarrow> receives god f)"
  using a_perfection_in_act_can_be_imparted_while_no_perfection_is_open_to_passive_acquisition[where god=god and perfection=perfection and actual=actual and imparts=imparts and receives=receives and lacks=lacks, OF assms] by blast

lemma identity_of_divine_act_and_power_excludes_a_strict_ranking_of_one_above_the_other:
  fixes operation power essence :: "'kind"
    and better :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "operation = essence \<and> power = essence"
    "\<forall> x. \<not> better x x"
  shows "operation = power \<and> \<not> better operation power"
  using assms by auto

lemma an_originating_principle_for_an_external_effect_can_be_the_same_reality_as_the_unoriginated_operation:
  fixes power operation essence effect :: "'kind"
    and originates :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "power = essence \<and> operation = essence"
    "originates power effect"
    "\<forall> p. \<not> originates p essence"
  shows "originates essence effect \<and> \<not> originates power operation \<and> effect \<noteq> operation"
  using assms by auto

lemma direction_command_and_execution_can_name_one_principle_without_identical_explanatory_senses:
  fixes god :: "'person"
    and knowledge will power :: "'kind"
    and denotes :: "'kind \<Rightarrow> 'person"
    and sense :: "'kind \<Rightarrow> 'kind"
    and synonymous :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "denotes knowledge = god \<and> denotes will = god \<and> denotes power = god"
    "sense knowledge \<noteq> sense power"
    "\<forall> a c. synonymous a c \<longrightarrow> sense a = sense c"
  shows "(denotes knowledge = denotes power \<and> denotes will = denotes power) \<and> \<not> synonymous knowledge power"
  using one_referent_diverse_conceptions[where god=god and a=knowledge and b=power and referent=denotes and sense=sense and synonymous=synonymous] assms by metis

end
