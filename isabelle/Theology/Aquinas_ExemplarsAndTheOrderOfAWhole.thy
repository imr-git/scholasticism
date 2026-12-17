theory Aquinas_ExemplarsAndTheOrderOfAWhole
  imports Aquinas_StatementsTensesAndPracticalKnowledge
begin

lemma the_objection_from_dionysius_excludes_ideas_only_if_their_role_and_location_are_restricted:
  fixes divineIdea :: "'kind"
    and servesAsMedium relevantIdea :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. relevantIdea x \<longrightarrow> servesAsMedium x"
    "\<not> servesAsMedium divineIdea"
  shows "\<not> relevantIdea divineIdea"
  using assms by auto

lemma the_objection_transfers_the_absence_of_a_divine_self_exemplar_to_every_creature_known_in_god:
  fixes god creature :: "'kind"
    and knownIn :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and hasIdea :: "'kind \<Rightarrow> bool"
  assumes "knownIn creature god"
    "\<not> hasIdea god"
    "\<forall> x. knownIn x god \<longrightarrow> (hasIdea x \<longrightarrow> hasIdea god)"
  shows "\<not> hasIdea creature"
  using assms by auto

lemma sufficiency_of_the_essence_excludes_an_additional_principle_only_under_a_distinctness_assumption:
  fixes essence :: "'kind"
    and neededIdea operative :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. operative x \<longrightarrow> x = essence"
    "\<forall> x. neededIdea x \<longrightarrow> operative x \<and> x \<noteq> essence"
  shows "\<not> (\<exists> x. neededIdea x)"
  using assms by auto

lemma augustines_condition_on_wisdom_requires_an_intelligible_exemplar_for_a_wise_knower:
  fixes sage :: "'person"
    and wise :: "'person \<Rightarrow> bool"
    and idea :: "'kind \<Rightarrow> bool"
    and grasps :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "wise sage"
    "\<forall> p. wise p \<longrightarrow> (\<exists> f. idea f \<and> grasps p f)"
  shows "\<exists> f. idea f \<and> grasps sage f"
  using assms by auto

lemma an_intentionally_produced_world_has_a_model_in_the_intelligent_agent:
  fixes world :: "'person"
    and intentional :: "'person \<Rightarrow> bool"
    and inMind resembles :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "intentional world"
    "\<forall> x. intentional x \<longrightarrow> (\<exists> f. inMind x f)"
    "\<forall> x f. intentional x \<longrightarrow> inMind x f \<longrightarrow> resembles x f"
  shows "\<exists> f. inMind world f \<and> resembles world f"
  using an_intentional_work_has_an_exemplar[where world=world and intentional=intentional and inMind=inMind and resembles=resembles, OF assms] .

lemma an_exemplar_and_a_form_known_in_an_intellect_have_distinguishable_relations_to_the_work:
  fixes built unbuilt :: "'kind"
    and conceived intendedForMaking executed :: "'kind \<Rightarrow> bool"
  assumes "conceived built \<and> intendedForMaking built \<and> executed built"
    "conceived unbuilt \<and> \<not> executed unbuilt"
  shows "(\<exists> x. conceived x \<and> intendedForMaking x \<and> executed x) \<and> \<not> (\<forall> x. conceived x \<longrightarrow> executed x)"
  using assms by auto

lemma rejecting_a_separately_subsistent_model_leaves_an_intelligible_model_in_the_divine_mind:
  fixes model :: "'kind"
    and conceivedInGod externalStandard subsistsSeparately :: "'kind \<Rightarrow> bool"
  assumes "conceivedInGod model \<and> \<not> subsistsSeparately model"
    "\<forall> x. externalStandard x \<longrightarrow> subsistsSeparately x"
  shows "conceivedInGod model \<and> \<not> externalStandard model"
  using assms by auto

lemma being_known_through_the_essence_does_not_make_god_his_own_work:
  fixes god creature :: "'kind"
    and knownThroughEssence producedByEssence hasProductiveIdea :: "'kind \<Rightarrow> bool"
  assumes "knownThroughEssence god \<and> knownThroughEssence creature"
    "\<not> producedByEssence god \<and> producedByEssence creature"
    "\<forall> x. hasProductiveIdea x \<longleftrightarrow> producedByEssence x"
  shows "(knownThroughEssence god \<and> \<not> hasProductiveIdea god) \<and> knownThroughEssence creature \<and> hasProductiveIdea creature"
  using assms by auto

lemma the_divine_essence_itself_serves_as_the_likeness_of_its_effects:
  fixes essence :: "'kind"
    and exemplarOf :: "'person \<Rightarrow> 'kind"
    and represents :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "\<forall> x. exemplarOf x = essence"
    "\<forall> x. represents essence x"
  shows "\<forall> x. represents (exemplarOf x) x \<and> \<not> (exemplarOf x \<noteq> essence)"
  using assms by simp

lemma distinct_ideas_would_split_the_essence_if_each_were_identical_to_it_in_the_same_respect:
  fixes first second essence :: "'kind"
  assumes "first = essence \<and> second = essence"
  shows "first = second"
  using assms by auto

lemma a_comparison_with_one_art_or_one_wisdom_assumes_an_individuating_rule_common_to_means_and_contents:
  fixes first second :: "'kind"
    and artFor :: "'kind \<Rightarrow> 'kind"
  assumes "artFor first = artFor second"
    "\<forall> x y. artFor x = artFor y \<longrightarrow> x = y"
  shows "first = second"
  using assms by auto

lemma the_appeal_to_temporal_creatures_requires_them_to_cause_the_eternal_distinctions:
  fixes creature comparison :: "'kind"
    and temporal eternal :: "'kind \<Rightarrow> bool"
    and causes :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "temporal creature"
    "eternal comparison"
    "\<forall> x y. temporal x \<longrightarrow> eternal y \<longrightarrow> \<not> causes x y"
  shows "\<not> causes creature comparison"
  using assms by auto

lemma the_proposed_dilemma_excludes_eternal_ideal_relations_only_if_it_exhausts_the_kinds_of_relation:
  fixes comparison :: "'kind"
    and explainsIdealPlurality temporalOnly additionalReal :: "'kind \<Rightarrow> bool"
  assumes "\<forall> r. explainsIdealPlurality r \<longrightarrow> temporalOnly r \<or> additionalReal r"
    "\<not> temporalOnly comparison \<and> \<not> additionalReal comparison"
  shows "\<not> explainsIdealPlurality comparison"
  using assms by auto

lemma augustines_unchanging_reasons_explain_changeable_effects_without_originating_with_them:
  fixes creature :: "'person"
    and reasonFor :: "'person \<Rightarrow> 'kind"
    and beginsAndEnds :: "'person \<Rightarrow> bool"
    and eternal unformed :: "'kind \<Rightarrow> bool"
  assumes "beginsAndEnds creature"
    "\<forall> x. beginsAndEnds x \<longrightarrow> eternal (reasonFor x)"
    "\<forall> f. eternal f \<longrightarrow> unformed f"
  shows "eternal (reasonFor creature) \<and> unformed (reasonFor creature)"
  using assms by auto

lemma an_intended_order_of_a_whole_requires_accounts_of_its_different_parts:
  fixes first second whole :: "'person"
    and plan :: "'person \<Rightarrow> 'kind"
    and partOf :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and knowsPlan :: "'kind \<Rightarrow> bool"
  assumes "partOf first whole \<and> partOf second whole"
    "plan first \<noteq> plan second"
    "knowsPlan (plan whole)"
    "\<forall> x w. partOf x w \<longrightarrow> knowsPlan (plan w) \<longrightarrow> knowsPlan (plan x)"
  shows "knowsPlan (plan first) \<and> knowsPlan (plan second) \<and> plan first \<noteq> plan second"
  using assms by auto

lemma one_essence_can_be_considered_under_several_creaturely_modes_of_imitation:
  fixes first second :: "'person"
    and mode :: "'person \<Rightarrow> 'kind"
    and ideaOf :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and means :: "'person \<Rightarrow> 'kind"
  assumes "mode first \<noteq> mode second"
    "\<forall> x. ideaOf (mode x) x"
    "means first = means second"
  shows "means first = means second \<and> (\<exists> f g. f \<noteq> g \<and> ideaOf f first \<and> ideaOf g second)"
  using plural_exemplars_from_distinct_modes_of_imitation[where a=first and b=second and mode=mode and ideaOf=ideaOf, OF assms(1,2)] assms(3) by blast

lemma different_accounts_under_one_essence_invalidate_a_transfer_of_identity_from_means_to_content:
  fixes first second :: "'person"
    and principle account :: "'person \<Rightarrow> 'kind"
  assumes "principle first = principle second"
    "account first \<noteq> account second"
  shows "\<not> (\<forall> x y. principle x = principle y \<longrightarrow> account x = account y)"
  using assms by auto

lemma reflection_on_what_is_known_allows_the_artisan_to_know_its_conceived_form_as_a_form:
  fixes house :: "'person"
    and conceivedPlan :: "'person \<Rightarrow> 'kind"
    and knowsWork reflectsOnKnowing :: "'person \<Rightarrow> bool"
    and knowsAsPlan :: "'kind \<Rightarrow> bool"
  assumes "knowsWork house \<and> reflectsOnKnowing house"
    "\<forall> w. knowsWork w \<longrightarrow> reflectsOnKnowing w \<longrightarrow> knowsAsPlan (conceivedPlan w)"
  shows "\<exists> f. f = conceivedPlan house \<and> knowsAsPlan f"
  using assms by auto

lemma comparing_an_essence_with_a_temporal_effect_does_not_make_the_effect_the_cause_of_the_comparison:
  fixes creature intellect comparison :: "'kind"
    and comparedWith causedBy :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "comparedWith comparison creature"
    "causedBy comparison intellect \<and> \<not> causedBy comparison creature"
  shows "causedBy comparison intellect \<and> \<not> (\<forall> x. comparedWith comparison x \<longrightarrow> causedBy comparison x)"
  using assms by auto

lemma an_understood_relation_in_god_supplies_the_case_omitted_from_the_dilemma:
  fixes comparison :: "'kind"
    and understoodInGod solelyInCreature realPersonal :: "'kind \<Rightarrow> bool"
  assumes "understoodInGod comparison \<and> \<not> solelyInCreature comparison \<and> \<not> realPersonal comparison"
  shows "\<not> (\<forall> x. understoodInGod x \<longrightarrow> solelyInCreature x \<or> realPersonal x)"
  using assms by auto

end
