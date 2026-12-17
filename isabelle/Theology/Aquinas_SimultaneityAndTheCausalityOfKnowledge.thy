theory Aquinas_SimultaneityAndTheCausalityOfKnowledge
  imports Aquinas_KnowingEffectsInTheirCause
begin

lemma the_one_object_restriction_for_actual_understanding_would_force_successive_acts:
  fixes god creature :: "'kind"
    and actFor :: "'kind \<Rightarrow> 'person"
  assumes "god \<noteq> creature"
    "\<forall> x y. actFor x = actFor y \<longrightarrow> x = y"
  shows "actFor god \<noteq> actFor creature"
  using assms(1) assms(2)[rule_format, of god creature] by blast

lemma the_inference_from_knowledge_in_a_cause_requires_every_such_knowledge_to_be_discursive:
  fixes effect :: "'kind"
    and knownInCause reachedByInference :: "'kind \<Rightarrow> bool"
  assumes "knownInCause effect"
    "\<forall> x. knownInCause x \<longrightarrow> reachedByInference x"
  shows "\<exists> x. knownInCause x \<and> reachedByInference x"
  using assms by auto

lemma knowing_created_causal_relations_more_perfectly_entails_discourse_only_if_our_route_transfers:
  fixes human god :: "'kind"
    and knowsMore :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and infersFromCauses :: "'kind \<Rightarrow> bool"
  assumes "infersFromCauses human"
    "knowsMore god human"
    "\<forall> x y. knowsMore x y \<longrightarrow> infersFromCauses y \<longrightarrow> infersFromCauses x"
  shows "infersFromCauses god"
  using assms by auto

lemma augustines_single_view_is_incompatible_with_alternating_between_absent_objects:
  fixes first second :: "'kind"
    and attends :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and divineView :: "'person \<Rightarrow> bool"
  assumes "\<forall> t k. divineView t \<longrightarrow> attends t k"
  shows "\<not> (\<exists> t. divineView t \<and> attends t first \<and> \<not> attends t second)"
  using assms by auto

lemma an_effect_already_seen_in_the_first_cause_is_neither_previously_unknown_nor_newly_inferred:
  fixes particular :: "'kind"
    and effect knownInCause previouslyUnknown newlyInferred :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. effect x \<longrightarrow> knownInCause x"
    "\<forall> x. knownInCause x \<longrightarrow> \<not> previouslyUnknown x"
    "\<forall> x. newlyInferred x \<longrightarrow> previouslyUnknown x"
    "effect particular"
  shows "knownInCause particular \<and> \<not> previouslyUnknown particular \<and> \<not> newlyInferred particular"
  using immediate_knowledge_excludes_discourse[where effect=effect and knownInCause=knownInCause and previouslyUnknown=previouslyUnknown and inferred=newlyInferred, OF assms(1,2,3), rule_format, of particular] assms(1)[rule_format, of particular] assms(2)[rule_format, of particular] assms(4) by blast

lemma an_inferential_passage_from_a_known_principle_requires_two_distinct_cognitive_stages:
  fixes before after :: "'person"
    and effect :: "'kind"
    and knowsAt :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<not> knowsAt before effect"
    "knowsAt after effect"
  shows "before \<noteq> after"
  using assms by auto

lemma one_act_can_include_distinct_objects_known_in_one_medium:
  fixes whole left right :: "'kind"
    and knownInAct :: "'kind \<Rightarrow> bool"
    and partOf :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "knownInAct whole"
    "partOf left whole \<and> partOf right whole \<and> left \<noteq> right"
    "\<forall> x. partOf x whole \<longrightarrow> knownInAct whole \<longrightarrow> knownInAct x"
  shows "knownInAct left \<and> knownInAct right \<and> left \<noteq> right"
  using assms by auto

lemma seeing_an_effect_in_a_cause_at_the_outset_excludes_later_discovery_from_initial_ignorance:
  fixes cause effect :: "'kind"
    and knowsAt :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and seesIn :: "'person \<Rightarrow> 'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> t. knowsAt t cause \<longrightarrow> seesIn t effect cause"
    "\<forall> t x c. seesIn t x c \<longrightarrow> knowsAt t x"
  shows "\<not> (\<exists> t. knowsAt t cause \<and> \<not> knowsAt t effect)"
  using assms by auto

lemma grasp_of_a_created_causal_connection_does_not_make_that_connection_a_cause_of_divine_knowledge:
  fixes createdCause effect :: "'kind"
    and knownToBeCause producesNewKnowledge :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "knownToBeCause createdCause effect"
    "\<not> producesNewKnowledge createdCause effect"
  shows "\<not> (\<forall> c e. knownToBeCause c e \<longrightarrow> producesNewKnowledge c e)"
  using assms by auto

lemma ordinary_foreknowledge_of_an_event_does_not_by_itself_make_that_knowledge_its_efficient_cause:
  fixes event :: "'kind"
    and foreknown future madeByBareKnowledge :: "'kind \<Rightarrow> bool"
  assumes "future event"
    "\<forall> x. future x \<longrightarrow> foreknown x"
    "\<not> madeByBareKnowledge event"
  shows "foreknown event \<and> \<not> (\<forall> x. foreknown x \<longrightarrow> madeByBareKnowledge x)"
  using assms by auto

lemma eternity_of_the_plan_requires_eternity_of_the_effect_only_if_the_effect_must_coexist_at_every_stage:
  fixes planPresent effectPresent :: "'kind \<Rightarrow> bool"
  assumes "\<forall> t. planPresent t"
    "\<forall> t. planPresent t \<longrightarrow> effectPresent t"
  shows "\<forall> t. effectPresent t"
  using assms by auto

lemma the_priority_of_a_measured_object_excludes_productive_knowledge_only_under_a_receptive_model:
  fixes house knowledge :: "'kind"
    and measures causes :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "measures house knowledge"
    "\<forall> x y. measures x y \<longrightarrow> \<not> causes y x"
  shows "\<not> causes knowledge house"
  using assms by auto

lemma augustines_direction_of_dependence_excludes_learning_the_creature_from_its_prior_existence:
  fixes creature divineKnowledge :: "'kind"
    and dependsOn learnsFrom :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "dependsOn creature divineKnowledge"
    "\<forall> x y. dependsOn x y \<longrightarrow> \<not> dependsOn y x"
    "\<forall> x y. learnsFrom x y \<longrightarrow> dependsOn x y"
  shows "\<not> learnsFrom divineKnowledge creature"
  using assms by auto

lemma knowledge_of_opposites_needs_a_determination_of_will_to_explain_one_product:
  fixes intended contrary :: "'kind"
    and conceived chosen :: "'kind \<Rightarrow> bool"
  assumes "conceived intended \<and> conceived contrary"
    "chosen intended \<and> \<not> chosen contrary"
  shows "(conceived intended \<and> chosen intended) \<and> \<not> (\<forall> x. conceived x \<longrightarrow> chosen x)"
  using assms by auto

lemma a_produced_work_has_a_known_plan_and_a_determination_of_will_under_the_artisan_account:
  fixes work :: "'person"
    and effect :: "'person \<Rightarrow> bool"
    and plan :: "'person \<Rightarrow> 'kind"
    and produces chosen :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and knownForm :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. effect x \<longrightarrow> knownForm (plan x)"
    "\<forall> x. effect x \<longrightarrow> chosen (plan x) x"
    "\<forall> f x. knownForm f \<longrightarrow> chosen f x \<longrightarrow> produces f x"
    "effect work"
  shows "\<exists> f. knownForm f \<and> chosen f work \<and> produces f work"
  using productive_knowledge_requires_determination_by_will[where effect=effect and plan=plan and produces=produces and chosen=chosen and knownForm=knownForm, OF assms(1,2,3), rule_format, of work] assms(4) by blast

lemma inference_from_a_future_event_to_its_foreknowledge_gives_no_created_cause_of_divine_knowledge:
  fixes work knowledge :: "'kind"
    and future foreknown created :: "'kind \<Rightarrow> bool"
    and causes :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "future work \<and> created work"
    "\<forall> x. future x \<longrightarrow> foreknown x"
    "\<not> created knowledge"
    "\<forall> x y. created x \<longrightarrow> causes x y \<longrightarrow> created y"
  shows "foreknown work \<and> \<not> causes work knowledge"
  using a_temporal_work_cannot_be_the_origin_of_uncreated_knowledge[where work=work and knowledge=knowledge and created=created and causes=causes] assms(1,3,4) assms(2)[rule_format, of work] by blast

lemma an_enduring_plan_with_a_specified_beginning_need_not_have_an_always_present_work:
  fixes earlier beginning :: "'kind"
    and planned existsAt specifiedFor :: "'kind \<Rightarrow> bool"
  assumes "\<not> specifiedFor earlier \<and> specifiedFor beginning"
    "\<forall> t. planned t"
    "\<forall> t. existsAt t \<longleftrightarrow> specifiedFor t"
  shows "(planned earlier \<and> planned beginning) \<and> \<not> existsAt earlier \<and> existsAt beginning"
  using assms by auto

lemma the_same_house_measures_observation_and_is_measured_by_the_builders_plan:
  fixes plan house observation :: "'kind"
    and measures :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "measures plan house"
    "measures house observation"
    "\<forall> x y. measures x y \<longrightarrow> \<not> measures y x"
  shows "measures plan house \<and> measures house observation \<and> \<not> measures house plan"
  using assms by auto

end
