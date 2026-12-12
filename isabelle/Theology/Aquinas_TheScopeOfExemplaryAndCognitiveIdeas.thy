theory Aquinas_TheScopeOfExemplaryAndCognitiveIdeas
  imports Aquinas_ExemplarsAndTheOrderOfAWhole
begin

lemma a_known_evil_is_a_counterexample_to_a_positive_exemplar_for_everything_known:
  fixes fault :: "'kind"
    and known positiveModel :: "'kind \<Rightarrow> bool"
  assumes "known fault"
    "\<not> positiveModel fault"
  shows "\<not> (\<forall> x. known x \<longrightarrow> positiveModel x)"
  using assms by auto

lemma a_never_realized_possible_cannot_have_an_effective_exemplar_if_every_such_exemplar_issues_in_a_work:
  fixes alternative :: "'person"
    and known productiveModel :: "'person \<Rightarrow> bool"
    and madeAt :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "known alternative"
    "\<forall> t. \<not> madeAt alternative t"
    "\<forall> x. productiveModel x \<longrightarrow> (\<exists> t. madeAt x t)"
  shows "known alternative \<and> \<not> productiveModel alternative"
  using assms by auto

lemma the_objection_about_prime_matter_requires_a_proper_form_of_its_own_for_every_exemplified_object:
  fixes matter :: "'kind"
    and known hasOwnForm hasSeparateIdea :: "'kind \<Rightarrow> bool"
  assumes "known matter \<and> \<not> hasOwnForm matter"
    "\<forall> x. hasSeparateIdea x \<longrightarrow> hasOwnForm x"
  shows "known matter \<and> \<not> hasSeparateIdea matter"
  using assms by auto

lemma excluding_even_one_known_kind_from_ideas_defeats_an_unqualified_generalization:
  fixes individual genus accidentKind :: "'kind"
    and known hasSeparateIdea :: "'kind \<Rightarrow> bool"
  assumes "known individual \<and> known genus \<and> known accidentKind"
    "\<not> hasSeparateIdea individual"
  shows "\<not> (\<forall> x. known x \<longrightarrow> hasSeparateIdea x)"
  using assms by auto

lemma a_proper_account_in_the_divine_mind_supplies_an_idea_in_the_cognitive_sense:
  fixes known :: "'person \<Rightarrow> bool"
    and properAccount cognitiveIdea :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "\<forall> x. known x \<longrightarrow> (\<exists> f. properAccount f x)"
    "\<forall> f x. properAccount f x \<longrightarrow> cognitiveIdea f x"
  shows "\<forall> x. known x \<longrightarrow> (\<exists> f. cognitiveIdea f x)"
  using assms by blast

lemma an_actual_work_and_a_never_realized_intelligible_have_different_exemplary_status:
  fixes work alternative :: "'person"
    and instant :: "'kind"
    and madeAt :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and intelligible hasAccount hasExemplar :: "'person \<Rightarrow> bool"
  assumes "\<forall> x. hasExemplar x \<longrightarrow> (\<exists> t. madeAt x t)"
    "\<forall> x t. madeAt x t \<longrightarrow> hasExemplar x"
    "\<forall> x. intelligible x \<longrightarrow> hasAccount x"
    "madeAt work instant"
    "intelligible alternative \<and> (\<forall> t. \<not> madeAt alternative t)"
  shows "hasExemplar work \<and> hasAccount alternative \<and> \<not> hasExemplar alternative"
  using cognitive_idea_extends_beyond_production[where madeAt=madeAt and intelligible=intelligible and hasAccount=hasAccount and hasExemplar=hasExemplar, OF assms(1,2,3)] assms(4,5) by blast

lemma a_privation_can_be_known_through_its_good_without_an_exemplar_or_positive_account_of_its_own:
  fixes fault :: "'person"
    and good :: "'kind"
    and privationOf knownThrough :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and ownPositiveAccount produced hasExemplar :: "'person \<Rightarrow> bool"
  assumes "privationOf fault good"
    "\<forall> x g. privationOf x g \<longrightarrow> knownThrough x g"
    "\<not> ownPositiveAccount fault \<and> \<not> produced fault"
    "\<forall> x. hasExemplar x \<longrightarrow> produced x"
  shows "knownThrough fault good \<and> \<not> ownPositiveAccount fault \<and> \<not> hasExemplar fault"
  using assms by auto

lemma an_unmade_possibility_is_known_under_its_own_account_while_remaining_only_virtually_practical:
  fixes alternative :: "'kind"
    and producible produced practicalAsToEnd purelySpeculative hasAccount :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. practicalAsToEnd x \<longleftrightarrow> produced x"
    "\<forall> x. \<not> producible x \<longrightarrow> purelySpeculative x"
    "\<forall> x. produced x \<longrightarrow> producible x"
    "producible alternative \<and> \<not> produced alternative"
    "\<forall> x. producible x \<longrightarrow> hasAccount x"
  shows "hasAccount alternative \<and> \<not> practicalAsToEnd alternative"
  using practical_knowledge_depends_on_a_productive_end[where producible=producible and produced=produced and practicalAsToEnd=practicalAsToEnd and purelySpeculative=purelySpeculative, OF assms(1,2,3)] assms(4) assms(5)[rule_format, of alternative] by blast

lemma the_idea_of_the_composite_includes_its_matter_without_a_second_pattern_for_bare_matter:
  fixes matter compound :: "'person"
    and exemplar :: "'kind"
    and plannedBy :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and constituent :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and separatelyProduced :: "'person \<Rightarrow> bool"
  assumes "plannedBy compound exemplar"
    "constituent matter compound"
    "\<forall> x w f. constituent x w \<longrightarrow> plannedBy w f \<longrightarrow> plannedBy x f"
    "\<not> separatelyProduced matter"
  shows "plannedBy matter exemplar \<and> \<not> separatelyProduced matter"
  using assms by auto

lemma a_genus_and_an_inseparable_feature_are_reached_through_the_plan_for_the_concrete_species_or_subject:
  fixes genus species feature subject :: "'person"
    and model :: "'person \<Rightarrow> 'kind"
    and producedOnlyWith :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "producedOnlyWith genus species \<and> producedOnlyWith feature subject"
    "\<forall> x y. producedOnlyWith x y \<longrightarrow> model x = model y"
  shows "model genus = model species \<and> model feature = model subject"
  using assms(1) assms(2)[rule_format, of genus species] assms(2)[rule_format, of feature subject] by blast

lemma a_later_painting_can_require_a_new_design_distinct_from_the_plan_of_the_completed_house:
  fixes house painting :: "'person"
    and design :: "'person \<Rightarrow> 'kind"
    and plannedAtConstruction :: "'kind \<Rightarrow> bool"
  assumes "plannedAtConstruction (design house)"
    "\<not> plannedAtConstruction (design painting)"
  shows "design painting \<noteq> design house"
  using assms by auto

lemma divine_providence_reaches_a_particular_as_such_beyond_the_preservation_of_its_species:
  fixes individual :: "'person"
    and singular providedFor intendedAsThis :: "'person \<Rightarrow> bool"
  assumes "singular individual"
    "\<forall> x. singular x \<longrightarrow> providedFor x"
    "\<forall> x. singular x \<longrightarrow> providedFor x \<longrightarrow> intendedAsThis x"
  shows "providedFor individual \<and> intendedAsThis individual"
  using assms by auto

end
