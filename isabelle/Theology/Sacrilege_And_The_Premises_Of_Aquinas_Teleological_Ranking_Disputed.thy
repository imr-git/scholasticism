theory Sacrilege_And_The_Premises_Of_Aquinas_Teleological_Ranking_Disputed
  imports The_Marital_Promise_Family_Reverence_And_Transmitted_Degrees_Of_Affinity_Disputed
begin

lemma the_objection_from_two_genera_requires_that_no_one_act_can_be_described_under_both_formal_grounds:
  fixes breachOfChastity affectsDedication sacrilege :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "breachOfChastity act"
    "affectsDedication act"
    "\<forall> a. affectsDedication a \<longrightarrow> sacrilege a"
  shows "\<exists> a. breachOfChastity a \<and> sacrilege a"
  by (rule violation_of_a_religious_dedication_can_add_a_sacrilegious_aspect[where breachOfChastity=breachOfChastity and violatesDedication=affectsDedication and sacrilegious=sacrilege and act=act, OF assms])

lemma omission_from_a_list_of_intrinsic_species_does_not_exclude_an_additional_sacrilegious_description:
  fixes independentEntry additionalAspect :: "'a \<Rightarrow> bool"
    and sacrilege :: "'a"
  assumes "\<not> independentEntry sacrilege"
    "additionalAspect sacrilege"
  shows "\<not> (\<forall> a. additionalAspect a \<longrightarrow> independentEntry a)"
  using assms by blast

lemma wrongdoing_around_other_sacred_things_allows_more_than_one_kind_of_sacrilegious_act:
  fixes sacrilegious :: "'a \<Rightarrow> bool"
    and ordinaryKind :: "'a \<Rightarrow> 'k"
    and first second :: "'a"
  assumes "sacrilegious first \<and> sacrilegious second"
    "ordinaryKind first \<noteq> ordinaryKind second"
  shows "\<not> (\<forall> a b. sacrilegious a \<longrightarrow> sacrilegious b \<longrightarrow> ordinaryKind a = ordinaryKind b)"
  using assms by blast

lemma augustines_analogy_between_boundaries_of_property_and_conduct_assumes_an_additional_respect_of_sacred_dedication:
  fixes assigned sacred owedReverence :: "'g \<Rightarrow> bool"
    and dedicated :: "'g"
  assumes "assigned dedicated"
    "\<forall> g. assigned g \<longrightarrow> sacred g"
    "\<forall> g. sacred g \<longrightarrow> owedReverence g"
  shows "owedReverence dedicated"
  by (rule dedication_to_divine_worship_grounds_the_reverence_due_a_sacred_thing[where assignedToWorship=assigned and sacred=sacred and owedReverence=owedReverence and vessel=dedicated, OF assms])

lemma a_shared_material_description_can_receive_a_second_formal_description_by_reference_to_the_sacred:
  fixes description :: "'a \<Rightarrow> 'd"
    and violatesSacred :: "'a \<Rightarrow> bool"
    and dedicated ordinary :: "'a"
  assumes "description dedicated = description ordinary"
    "violatesSacred dedicated"
    "\<not> violatesSacred ordinary"
  shows "\<not> (\<forall> a b. description a = description b \<longrightarrow> (violatesSacred a \<longleftrightarrow> violatesSacred b))"
  by (rule a_formal_ground_of_irreverence_can_distinguish_similar_material_acts[where materialDescription=description and violatesSacred=violatesSacred and sacredCase=dedicated and ordinaryCase=ordinary, OF assms])

lemma a_secondary_religious_wrong_can_overlap_several_of_the_canonical_categories:
  fixes violatesDedication :: "'a \<Rightarrow> bool"
    and category :: "'a \<Rightarrow> 'k"
    and first second :: "'a"
  assumes "violatesDedication first \<and> violatesDedication second"
    "category first \<noteq> category second"
  shows "\<not> (\<forall> a b. violatesDedication a \<longrightarrow> violatesDedication b \<longrightarrow> category a = category b)"
  using assms by blast

lemma differing_proximate_acts_can_each_violate_a_dedication_while_some_dedications_specifically_concern_chastity:
  fixes violatesDedication concernsChastity :: "'a \<Rightarrow> bool"
    and vowedCase otherCase :: "'a"
  assumes "violatesDedication vowedCase \<and> concernsChastity vowedCase"
    "violatesDedication otherCase \<and> \<not> concernsChastity otherCase"
  shows "(\<exists> a. violatesDedication a \<and> concernsChastity a) \<and> \<not> (\<forall> a. violatesDedication a \<longrightarrow> concernsChastity a)"
  by (rule accidentally_conjoined_species_can_diverge[where theft=violatesDedication and adulterousPurpose=concernsChastity and both=vowedCase and other=otherCase, OF assms])

lemma a_canonical_list_with_a_restricted_domain_cannot_by_omission_settle_the_full_extension_of_the_medieval_category:
  fixes listed classified :: "'a \<Rightarrow> bool"
    and caseAtIssue :: "'a"
  assumes "\<not> listed caseAtIssue"
    "classified caseAtIssue"
  shows "\<not> (\<forall> a. classified a \<longrightarrow> listed a)"
  using assms by blast

lemma aristotles_description_by_excess_would_exclude_the_common_subject_only_under_a_rule_that_different_degrees_have_different_matters:
  fixes matter :: "'a \<Rightarrow> 'm"
    and extreme ordinary :: "'a"
  assumes "extreme \<noteq> ordinary"
    "matter extreme = matter ordinary"
  shows "\<not> (\<forall> a b. a \<noteq> b \<longrightarrow> matter a \<noteq> matter b)"
  using assms by blast

lemma an_acts_capacity_for_generation_and_the_end_an_agent_actually_seeks_are_distinct_predicates:
  fixes seeksPleasure generative :: "'a \<Rightarrow> bool"
    and caseAtIssue :: "'a"
  assumes "seeksPleasure caseAtIssue"
    "\<not> generative caseAtIssue"
  shows "\<not> (\<forall> a. seeksPleasure a \<longrightarrow> generative a)"
  using assms by blast

lemma a_gloss_on_second_corinthians_identifies_a_subclass_only_under_the_glosss_interpretation_of_the_pauline_term:
  fixes genericFault violatesGenerativeOrder inSubclass :: "'a \<Rightarrow> bool"
    and other :: "'a"
  assumes "genericFault other"
    "\<not> violatesGenerativeOrder other"
    "\<forall> a. inSubclass a \<longrightarrow> violatesGenerativeOrder a"
  shows "\<exists> a. genericFault a \<and> \<not> inSubclass a"
  by (rule the_additional_natural_order_predicate_narrows_a_theological_classification[where contraryToRationalOrder=genericFault and violatesGenerativeOrder=violatesGenerativeOrder and classifiedInSubclass=inSubclass and ordinaryCase=other, OF assms])

lemma a_restriction_on_which_classes_a_list_covers_explains_an_omission_without_making_the_list_internally_inconsistent:
  fixes listed covered :: "'a \<Rightarrow> bool"
    and caseAtIssue :: "'a"
  assumes "\<forall> a. listed a \<longrightarrow> covered a"
    "\<not> covered caseAtIssue"
  shows "\<not> listed caseAtIssue"
  using assms by blast

lemma a_distinction_by_degree_or_excess_does_not_entail_a_change_of_matter:
  fixes matter :: "'a \<Rightarrow> 'm"
    and degree :: "'a \<Rightarrow> 'k"
    and first second :: "'a"
  assumes "matter first = matter second"
    "degree first \<noteq> degree second"
  shows "\<not> (\<forall> a b. matter a = matter b \<longrightarrow> degree a = degree b)"
  using assms by blast

lemma the_desired_end_can_be_present_where_the_biological_outcome_named_in_the_objection_is_absent:
  fixes seeksPleasure intendsGeneration :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "seeksPleasure act"
    "\<not> intendsGeneration act"
  shows "\<exists> a. seeksPleasure a \<and> \<not> intendsGeneration a"
  using assms by blast

lemma the_objection_from_injury_to_a_neighbor_uses_a_distinct_criterion_of_gravity:
  fixes greaterPersonalInjury higherUnderTeleology :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and first second :: "'a"
  assumes "greaterPersonalInjury first second"
    "\<not> higherUnderTeleology first second"
  shows "\<not> (\<forall> a b. greaterPersonalInjury a b \<longrightarrow> higherUnderTeleology a b)"
  using assms by blast

lemma the_objection_from_sacrilege_requires_an_additional_rule_comparing_two_different_claims_of_offense_against_god:
  fixes offendsGod :: "'a \<Rightarrow> bool"
    and graver :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and sacrilege other :: "'a"
  assumes "offendsGod sacrilege \<and> offendsGod other"
    "\<not> graver sacrilege other"
  shows "\<not> (\<forall> a b. offendsGod a \<longrightarrow> offendsGod b \<longrightarrow> graver a b)"
  using assms by blast

lemma kinship_closeness_yields_a_comparative_ranking_only_if_that_is_the_relevant_order_of_goods:
  fixes harmsCloserRelative graver :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and first second :: "'a"
  assumes "harmsCloserRelative first second"
    "\<forall> a b. harmsCloserRelative a b \<longrightarrow> graver a b"
  shows "graver first second"
  using assms by blast

lemma a_ranking_by_absence_of_a_feature_need_not_be_a_ranking_by_misuse_of_an_object:
  fixes lacksMoreOfUse greaterMisuse :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and first second :: "'a"
  assumes "lacksMoreOfUse first second"
    "\<not> greaterMisuse first second"
  shows "\<not> (\<forall> a b. lacksMoreOfUse a b \<longrightarrow> greaterMisuse a b)"
  using assms by blast

lemma the_rank_attributed_to_augustine_can_be_derived_only_after_assigning_priority_to_the_principle_aquinas_invokes:
  fixes violatesPrinciple underminesDependent higherByCriterion :: "'a \<Rightarrow> bool"
    and caseAtIssue :: "'a"
  assumes "violatesPrinciple caseAtIssue"
    "\<forall> a. violatesPrinciple a \<longrightarrow> underminesDependent a"
    "\<forall> a. underminesDependent a \<longrightarrow> higherByCriterion a"
  shows "higherByCriterion caseAtIssue"
  by (rule the_authors_ranking_depends_on_a_priority_assigned_to_principles[where violatesPrinciple=violatesPrinciple and underminesDependentOrder=underminesDependent and higherOnPrincipleCriterion=higherByCriterion and caseInQuestion=caseAtIssue, OF assms])

lemma the_inference_to_an_offense_against_god_depends_on_the_doctrine_that_god_established_the_order_at_issue:
  fixes violates :: "'a \<Rightarrow> 'o \<Rightarrow> bool"
    and institutedByGod :: "'o \<Rightarrow> bool"
    and offenseOnAuthorsAccount :: "'a \<Rightarrow> bool"
    and act :: "'a"
    and purportedOrder :: "'o"
  assumes "institutedByGod purportedOrder"
    "violates act purportedOrder"
    "\<forall> a obj. institutedByGod obj \<longrightarrow> violates a obj \<longrightarrow> offenseOnAuthorsAccount a"
  shows "offenseOnAuthorsAccount act"
  using assms by blast

lemma the_precedence_given_to_natural_over_superadded_order_is_an_explicit_premise_of_aquinass_comparison_with_sacrilege:
  fixes orderAtIssue :: "'a \<Rightarrow> 'o"
    and prior :: "'o \<Rightarrow> 'o \<Rightarrow> bool"
    and rankedAbove :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and first sacrilege :: "'a"
  assumes "prior (orderAtIssue first) (orderAtIssue sacrilege)"
    "\<forall> a b. prior (orderAtIssue a) (orderAtIssue b) \<longrightarrow> rankedAbove a b"
  shows "rankedAbove first sacrilege"
  using assms by blast

lemma priority_of_shared_specific_nature_over_an_individual_tie_is_a_further_premise_in_aquinass_ranking:
  fixes closerInNature normativelyPrior :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
    and commonNature particularTie :: "'g"
  assumes "closerInNature commonNature particularTie"
    "\<forall> a b. closerInNature a b \<longrightarrow> normativelyPrior a b"
  shows "normativelyPrior commonNature particularTie"
  using assms by blast

lemma the_final_subdivision_depends_on_preferring_a_measure_of_misuse_to_one_of_omission:
  fixes moreMisuse moreOmission rankedAbove :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and first second :: "'a"
  assumes "moreMisuse first second"
    "moreOmission second first"
    "\<forall> a b. moreMisuse a b \<longrightarrow> rankedAbove a b"
  shows "rankedAbove first second \<and> moreOmission second first"
  using assms by blast

end
