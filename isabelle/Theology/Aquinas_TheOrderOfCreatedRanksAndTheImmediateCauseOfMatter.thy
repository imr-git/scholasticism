theory Aquinas_TheOrderOfCreatedRanksAndTheImmediateCauseOfMatter
  imports Aquinas_TheEndOfEachPartAndTheGoodOfTheCreatedWhole
begin

lemma the_order_of_governance_would_imply_a_created_mediator_of_production_only_if_the_same_intermediaries_belong_to_both_orders:
  fixes angel :: "'person"
    and body :: "'kind"
    and governs produces :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and wiseRule wiseProduction :: "'kind \<Rightarrow> bool"
  assumes "wiseProduction body"
    "wiseRule body \<and> governs angel body"
    "\<forall> a x. wiseRule x \<longrightarrow> wiseProduction x \<longrightarrow> governs a x \<longrightarrow> produces a x"
  shows "produces angel body \<and> (\<not> produces angel body \<longrightarrow> \<not> (\<forall> a x. governs a x \<longrightarrow> produces a x))"
  using assms by blast

lemma unequal_perfections_force_distinct_immediate_causes_under_the_additional_premise_that_one_cause_must_always_have_one_kind_of_effect:
  fixes body spirit :: "'kind"
    and source :: "'kind \<Rightarrow> 'person"
    and grade :: "'kind \<Rightarrow> nat"
  assumes "grade body < grade spirit"
    "\<forall> x y. source x = source y \<longrightarrow> grade x = grade y"
  shows "source body \<noteq> source spirit \<and> body \<noteq> spirit"
  proof -
  have n: "grade body \<noteq> grade spirit" using assms(1) by simp
  have d: "source body \<noteq> source spirit" using n assms(2)[rule_format, of body spirit] by blast
  show ?thesis using d by auto
qed

lemma the_step_from_a_finite_effect_to_its_actual_production_by_a_spirit_needs_both_a_power_measure_and_a_principle_of_actualization:
  fixes spirit :: "'person"
    and body :: "'kind"
    and finite :: "'kind \<Rightarrow> bool"
    and fitPowers :: "'person \<Rightarrow> bool"
    and canMake made :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "finite body"
    "fitPowers spirit"
    "\<forall> a x. fitPowers a \<longrightarrow> finite x \<longrightarrow> canMake a x"
  shows "canMake spirit body \<and> ((\<forall> a x. canMake a x \<longrightarrow> made a x) \<longrightarrow> made spirit body) \<and> (\<not> made spirit body \<longrightarrow> \<not> (\<forall> a x. canMake a x \<longrightarrow> made a x))"
  using assms by blast

lemma the_heaven_and_earth_of_genesis_include_the_first_bodily_subject_under_the_reading_that_creation_is_ascribed_to_god_immediately:
  fixes god :: "'person"
    and matter :: "'kind"
    and withinPair :: "'kind \<Rightarrow> bool"
    and createdInGenesis immediatelyMakes :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "withinPair matter"
    "\<forall> x. withinPair x \<longrightarrow> createdInGenesis god x"
    "\<forall> a x. createdInGenesis a x \<longrightarrow> immediatelyMakes a x"
  shows "createdInGenesis god matter \<and> immediatelyMakes god matter"
  using assms by blast

lemma being_extends_beyond_life_and_life_beyond_intelligence_given_a_living_nonintellectual_and_an_inanimate_instance:
  fixes plant stone :: "'kind"
    and existsInNature living understands :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. understands x \<longrightarrow> living x"
    "\<forall> x. living x \<longrightarrow> existsInNature x"
    "living plant \<and> \<not> understands plant"
    "existsInNature stone \<and> \<not> living stone"
  shows "(\<forall> x. understands x \<longrightarrow> existsInNature x) \<and> \<not> (\<forall> x. living x \<longrightarrow> understands x) \<and> \<not> (\<forall> x. existsInNature x \<longrightarrow> living x) \<and> plant \<noteq> stone"
  using assms by blast

lemma a_secondary_cause_needing_a_preexisting_subject_cannot_be_the_immediate_creator_of_a_bodys_entire_substance:
  fixes god :: "'person"
    and body :: "'kind"
    and creates :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and uses :: "'person \<Rightarrow> 'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<exists> a. creates a body"
    "\<forall> a x. a \<noteq> god \<longrightarrow> creates a x \<longrightarrow> (\<exists> s. uses a x s)"
    "\<forall> a x s. creates a x \<longrightarrow> \<not> uses a x s"
  shows "creates god body \<and> (\<forall> a. creates a body \<longrightarrow> a = god)"
  proof -
  have uni: "\<forall>a x. creates a x \<longrightarrow> a = god" using assms(2,3) by blast
  have id: "\<forall>a x. creates a x \<longrightarrow> creates a x" by simp
  have g: "creates god body" by (rule a_creator_of_matter_must_be_the_first_cause[where suppliesAllBeing=creates, OF id uni assms(1)])
  show ?thesis using g uni by blast
qed

lemma an_instrument_that_disposes_a_subject_cannot_supply_the_first_subject_by_that_very_instrumental_action:
  fixes angel :: "'person"
    and instrumental creates :: "'person \<Rightarrow> bool"
    and disposes uses :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "instrumental angel"
    "\<forall> a. instrumental a \<longrightarrow> (\<exists> op. disposes a op)"
    "\<forall> a op. disposes a op \<longrightarrow> (\<exists> m. uses a m)"
    "\<forall> a m. creates a \<longrightarrow> \<not> uses a m"
  shows "(\<exists> m. uses angel m) \<and> \<not> creates angel"
  proof -
  have p: "\<exists>m. uses angel m" using a_dispositive_instrument_needs_a_subject_for_its_proper_operation[where instrumental=instrumental and disposesBy=disposes and usesSubject=uses, OF assms(2,3)] assms(1) by blast
  show ?thesis using p assms(4) by blast
qed

lemma wisdom_can_institute_unequal_created_grades_without_assigning_one_creature_as_anothers_creator:
  fixes god higher lower :: "'kind"
    and grade :: "'kind \<Rightarrow> nat"
    and firstSource :: "'kind \<Rightarrow> 'kind"
  assumes "grade lower < grade higher"
    "firstSource higher = god \<and> firstSource lower = god"
    "god \<noteq> higher"
  shows "(firstSource lower = firstSource higher \<and> grade lower < grade higher) \<and> \<not> (\<forall> x y. grade x < grade y \<longrightarrow> firstSource x = y)"
  using assms by metis

lemma one_artisan_conceiving_two_different_patterns_can_produce_works_of_different_kinds_by_the_one_art:
  fixes artisan :: "'person"
    and left right :: "'kind"
    and maker :: "'kind \<Rightarrow> 'person"
    and pattern finishedForm :: "'kind \<Rightarrow> 'kind"
  assumes "maker left = artisan \<and> maker right = artisan"
    "pattern left \<noteq> pattern right"
    "\<forall> x. maker x = artisan \<longrightarrow> finishedForm x = pattern x"
  shows "(maker left = maker right \<and> finishedForm left \<noteq> finishedForm right) \<and> \<not> (\<forall> x y. maker x = maker y \<longrightarrow> finishedForm x = finishedForm y)"
  using assms by metis

lemma a_finite_effect_can_exceed_every_created_agents_power_when_the_mode_of_production_excludes_any_existing_capacity:
  fixes creator :: "'person"
    and body :: "'kind"
    and creature finitePower creates produces :: "'person \<Rightarrow> bool"
    and usesCapacity :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and finiteEffect :: "'kind \<Rightarrow> bool"
  assumes "finiteEffect body"
    "creates creator"
    "\<forall> a. creature a \<longrightarrow> finitePower a"
    "\<forall> a. finitePower a \<longrightarrow> produces a \<longrightarrow> (\<exists> p. usesCapacity a p)"
    "\<forall> a. creates a \<longrightarrow> produces a"
    "\<forall> a p. creates a \<longrightarrow> \<not> usesCapacity a p"
  shows "(finiteEffect body \<and> \<not> finitePower creator) \<and> \<not> creature creator"
  using an_agent_whose_finite_power_presupposes_some_passive_capacity_cannot_create_without_a_subject[where creature=creature and finitePower=finitePower and creates=creates and produces=produces and usesCapacity=usesCapacity, OF assms(3,4,5,6)] assms(1,2) by blast

end
