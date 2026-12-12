theory Aquinas_SupplementContritionSpecification
  imports Aquinas_SupplementContritionObjects
begin

lemma the_objector_transfers_the_futurity_of_a_choice_to_its_object:
  fixes choice :: "'e"
    and deed :: "'f"
    and futureAct :: "'e \<Rightarrow> bool"
    and futureObject :: "'f \<Rightarrow> bool"
    and considers :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "futureAct choice"
      "considers choice deed"
      "(\<forall> x y. futureAct x \<longrightarrow> considers x y \<longrightarrow> futureObject y)"
  shows "futureObject deed"
  using assms by blast

lemma later_harm_can_enter_the_account_of_an_earlier_cause:
  fixes blow deathEvent :: "'e"
    and timeOf :: "'e \<Rightarrow> nat"
    and responsibleFor :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "timeOf blow < timeOf deathEvent"
      "responsibleFor blow deathEvent"
  shows "(\<exists> x y. responsibleFor x y \<and> timeOf x < timeOf y)"
  using assms by blast

lemma the_temporal_object_of_penance_carries_to_contrition_as_its_part:
  fixes isContrition actOfPenance recallsPastFault :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. isContrition x \<longrightarrow> actOfPenance x)"
      "(\<forall> x. actOfPenance x \<longrightarrow> recallsPastFault x)"
  shows "(\<forall> x. isContrition x \<longrightarrow> recallsPastFault x)"
  using assms by blast

lemma future_thinking_can_take_an_earlier_act_as_its_object:
  fixes thought event :: "'e"
    and timeOf :: "'e \<Rightarrow> nat"
    and considers :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and now :: "nat"
  assumes "timeOf event < now"
      "now < timeOf thought"
      "considers thought event"
  shows "considers thought event \<and> timeOf event < timeOf thought"
  using assms by auto

lemma a_causal_liability_already_present_can_be_distinguished_from_later_accidental_sorrow:
  fixes before after :: "'e"
    and essentialGuilt groundsForSorrow :: "'e \<Rightarrow> nat"
  assumes "essentialGuilt before = essentialGuilt after"
      "groundsForSorrow before < groundsForSorrow after"
  shows "essentialGuilt before = essentialGuilt after \<and> groundsForSorrow before \<noteq> groundsForSorrow after"
  using assms by auto

lemma the_psalm_would_require_contrition_for_anothers_fault_under_an_unqualified_petition_rule:
  fixes supplicant :: "'e"
    and neighborsFault :: "'f"
    and asksPardon contriteOver :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "asksPardon supplicant neighborsFault"
      "(\<forall> x y. asksPardon x y \<longrightarrow> contriteOver x y)"
  shows "contriteOver supplicant neighborsFault"
  using assms by blast

lemma identifying_all_charitable_sorrow_with_contrition_would_extend_contrition_to_anothers_deed:
  fixes neighbor self :: "'e"
    and deed :: "'f"
    and grievesOver contriteOver :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "grievesOver self deed"
      "(\<forall> y. grievesOver self y \<longrightarrow> grievesOver neighbor y)"
      "(\<forall> x y. grievesOver x y \<longrightarrow> contriteOver x y)"
  shows "contriteOver neighbor deed"
  using assms by blast

lemma the_scope_of_personal_penance_excludes_an_act_for_which_the_person_is_not_responsible:
  fixes person :: "'e"
    and alienDeed :: "'f"
    and contriteOver penitentFor personallyDid :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "\<not> personallyDid person alienDeed"
      "(\<forall> x y. contriteOver x y \<longrightarrow> penitentFor x y)"
      "(\<forall> x y. penitentFor x y \<longrightarrow> personallyDid x y)"
  shows "\<not> contriteOver person alienDeed"
  using assms by blast

lemma consenting_to_anothers_fault_can_create_a_distinct_personal_ground_for_repentance:
  fixes person other :: "'e"
    and deed :: "'f"
    and performs consents culpablyParticipates :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "performs other deed"
      "consents person deed"
      "(\<forall> x y. consents x y \<longrightarrow> culpablyParticipates x y)"
  shows "performs other deed \<and> culpablyParticipates person deed"
  using assms by blast

lemma charitable_grief_can_have_a_wider_range_than_personal_contrition:
  fixes neighborFault :: "'e"
    and grievesOver directContrition personallyResponsible :: "'e \<Rightarrow> bool"
  assumes "grievesOver neighborFault"
      "\<not> personallyResponsible neighborFault"
      "(\<forall> x. directContrition x \<longrightarrow> personallyResponsible x)"
  shows "(\<exists> x. grievesOver x \<and> \<not> directContrition x)"
  using assms by blast

lemma instantaneous_justification_cannot_include_serial_consideration_of_every_fault:
  fixes instantOfJustification :: "'e"
    and instantaneous recountsSerially :: "'e \<Rightarrow> bool"
  assumes "instantaneous instantOfJustification"
      "(\<forall> x. instantaneous x \<longrightarrow> \<not> recountsSerially x)"
  shows "\<not> recountsSerially instantOfJustification"
  using assms by blast

lemma one_shared_feature_would_make_a_single_general_contrition_sufficient_if_no_other_feature_mattered:
  fixes actualFault sharesAversion coveredByGeneralAct :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. actualFault x \<longrightarrow> sharesAversion x)"
      "(\<forall> x. sharesAversion x \<longrightarrow> coveredByGeneralAct x)"
  shows "(\<forall> x. actualFault x \<longrightarrow> coveredByGeneralAct x)"
  using assms by blast

lemma the_baptism_analogy_needs_transfer_of_the_efficiency_of_one_baptism_to_one_general_act:
  fixes fault :: "'e"
    and includedInBaptism includedInGeneralContrition :: "'e \<Rightarrow> bool"
  assumes "includedInBaptism fault"
      "(\<forall> x. includedInBaptism x \<longrightarrow> includedInGeneralContrition x)"
  shows "includedInGeneralContrition fault"
  using assms by blast

lemma a_remedy_specific_to_one_fault_does_not_on_that_ground_cover_a_distinct_fault:
  fixes remedy :: "'e"
    and first second :: "'f"
    and treats :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "(\<forall> z. treats remedy z \<longrightarrow> z = first)"
      "second \<noteq> first"
  shows "\<not> treats remedy second"
  using assms by blast

lemma particular_confession_supports_particular_contrition_given_an_expression_rule:
  fixes rememberedMortal confessParticularly contriteParticularly :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. rememberedMortal x \<longrightarrow> confessParticularly x)"
      "(\<forall> x. confessParticularly x \<longrightarrow> contriteParticularly x)"
  shows "(\<forall> x. rememberedMortal x \<longrightarrow> contriteParticularly x)"
  using assms by blast

lemma a_common_aversion_can_be_shared_by_faults_differing_in_their_causes:
  fixes first second :: "'e"
    and cause :: "'e \<Rightarrow> 'f"
    and aversion :: "'e \<Rightarrow> bool"
  assumes "aversion first"
      "aversion second"
      "cause first \<noteq> cause second"
  shows "aversion first \<and> aversion second \<and> first \<noteq> second"
  using assms by metis

lemma the_infinite_worth_of_christs_merit_does_not_eliminate_a_finite_agents_particular_contribution:
  fixes baptism contrition :: "'e"
    and drawsOnChristsMerit requiresOwnParticularAct :: "'e \<Rightarrow> bool"
  assumes "drawsOnChristsMerit baptism"
      "drawsOnChristsMerit contrition"
      "\<not> requiresOwnParticularAct baptism"
      "requiresOwnParticularAct contrition"
  shows "((\<exists> x. drawsOnChristsMerit x \<and> \<not> requiresOwnParticularAct x)) \<and> ((\<exists> y. drawsOnChristsMerit y \<and> requiresOwnParticularAct y))"
  using assms by blast

lemma generation_and_a_particular_alteration_have_different_scopes:
  fixes generation alteration :: "'act"
  assumes "contrary f" "contrary g" "f \<noteq> g" "\<And>x. contrary x \<Longrightarrow> removes generation x"
    "\<And>x. removes alteration x \<Longrightarrow> x = f"
  shows "removes generation f \<and> removes generation g \<and> \<not> removes alteration g \<and> generation \<noteq> alteration"
  using assms by metis

lemma one_regeneration_can_remove_all_faults_while_healing_addresses_each:
  assumes "\<And>f. fault f \<Longrightarrow> removes baptism f" "\<And>f. fault f \<Longrightarrow> \<exists>a. penitential a \<and> removes a f"
    "\<And>a f. penitential a \<Longrightarrow> removes a f \<Longrightarrow> addresses a f" "\<And>a f. penitential a \<Longrightarrow> addresses a f \<Longrightarrow> repents f \<and> confesses f"
  shows "(\<exists>b. \<forall>f. fault f \<longrightarrow> removes b f) \<and> (\<forall>f. fault f \<longrightarrow> repents f \<and> confesses f)" using assms by blast

end
