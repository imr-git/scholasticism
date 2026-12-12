theory Daniels_Abstention_The_Needs_Of_Embodied_Reason_And_The_Analogy_Of_Appetite_Disputed
  imports Aquinas_HumanKnowledge The_Need_Of_Life_The_Good_Of_The_Work_And_The_Reach_Of_Temperance_Disputed
begin

lemma daniels_abstention_in_mourning_excludes_a_rule_condemning_every_particular_abstention:
  fixes practicesAbstention commendable culpable :: "'a \<Rightarrow> bool"
    and danielsAct :: "'a"
  assumes "practicesAbstention danielsAct"
    "commendable danielsAct"
    "\<forall> a. commendable a \<longrightarrow> \<not> culpable a"
  shows "\<not> (\<forall> a. practicesAbstention a \<longrightarrow> culpable a)"
  using assms by blast

lemma the_gift_of_knowledge_reported_in_daniel_one_does_not_by_itself_make_universal_refusal_of_pleasure_the_cause:
  fixes followsSelectedRegimen receivesWisdom abandonsEveryPleasure :: "'p \<Rightarrow> bool"
    and youth :: "'p"
  assumes "followsSelectedRegimen youth \<and> receivesWisdom youth"
    "\<not> abandonsEveryPleasure youth"
  shows "\<not> (\<forall> p. followsSelectedRegimen p \<longrightarrow> receivesWisdom p \<longrightarrow> abandonsEveryPleasure p)"
  using assms by blast

lemma aristotles_advice_to_avoid_an_excess_yields_total_avoidance_only_if_every_instance_is_an_excess:
  fixes pleasant excessive toBeAvoided :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. pleasant a \<longrightarrow> excessive a"
    "\<forall> a. excessive a \<longrightarrow> toBeAvoided a"
  shows "\<forall> a. pleasant a \<longrightarrow> toBeAvoided a"
  using assms by blast

lemma an_abstention_that_omits_what_the_natural_end_requires_meets_the_criterion_of_a_defect_in_temperance:
  fixes omitsNecessary conformsToNaturalOrder temperate :: "'a \<Rightarrow> bool"
    and omission :: "'a"
  assumes "omitsNecessary omission"
    "\<forall> a. omitsNecessary a \<longrightarrow> \<not> conformsToNaturalOrder a"
    "\<forall> a. temperate a \<longrightarrow> conformsToNaturalOrder a"
  shows "\<not> temperate omission"
  using assms by blast

lemma daniels_intention_toward_contemplation_furnishes_a_case_of_reasoned_abstention_without_the_insensibility_under_discussion:
  fixes abstains meetsNeed culpablyInsensible :: "'a \<Rightarrow> bool"
    and danielsAct :: "'a"
  assumes "abstains danielsAct"
    "meetsNeed danielsAct"
    "\<forall> a. culpablyInsensible a \<longrightarrow> \<not> meetsNeed a"
  shows "\<exists> a. abstains a \<and> \<not> culpablyInsensible a"
  by (rule a_reasoned_abstention_can_differ_from_refusal_of_what_life_requires[where act=danielsAct and abstains=abstains and meetsNeed=meetsNeed and culpablyInsensible=culpablyInsensible]) (use assms in auto)+

lemma the_operation_of_embodied_reason_in_aquinas_account_requires_the_sustenance_on_which_the_sensory_organs_depend:
  fixes understands considersInParticular turnsToImage :: "'p \<Rightarrow> 'f \<Rightarrow> bool"
    and bodilyOrgansSupported receivesSustenance :: "'p \<Rightarrow> bool"
    and thinker :: "'p"
    and nature :: "'f"
  assumes "understands thinker nature"
    "\<forall> p f. understands p f \<longrightarrow> considersInParticular p f"
    "\<forall> p f. considersInParticular p f \<longrightarrow> turnsToImage p f"
    "\<forall> p f. turnsToImage p f \<longrightarrow> bodilyOrgansSupported p"
    "\<forall> p. bodilyOrgansSupported p \<longrightarrow> receivesSustenance p"
  shows "receivesSustenance thinker"
proof -
  have images: "turnsToImage thinker nature"
    by (rule embodied_understanding_requires_a_return_to_phantasms[where understands=understands and considersInParticular=considersInParticular]) (use assms in auto)+
  show ?thesis using images assms(4,5) by blast
qed

lemma the_remedy_against_excess_does_not_rule_out_a_use_that_agrees_with_the_appropriate_need: "permitted_use Necessary_For_Living_Well occ"
  by (rule strict_necessity_fitting_use_and_harm_are_distinct_cases_in_aquinas_account_of_pleasure[where occ=occ, THEN conjunct2, THEN conjunct2])

lemma jeromes_portrait_in_matthew_eighteen_challenges_a_literal_claim_about_children_but_leaves_an_analogy_open:
  fixes child intemperate :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "child person"
    "\<not> intemperate person"
  shows "\<not> (\<forall> p. child p \<longrightarrow> intemperate p)"
  using assms by blast

lemma the_presence_of_natural_desire_does_not_alone_establish_the_disorder_of_excessive_desire:
  fixes naturalDesire excessive intemperate :: "'a \<Rightarrow> bool"
    and appetite :: "'a"
  assumes "naturalDesire appetite"
    "\<not> excessive appetite"
    "\<forall> a. intemperate a \<longrightarrow> excessive a"
  shows "\<exists> a. naturalDesire a \<and> \<not> intemperate a"
  using assms by blast

lemma colossians_on_putting_away_wrong_desire_conflicts_with_nurturing_a_child_only_if_the_same_thing_is_nurtured_and_corrected:
  fixes nurtured corrected :: "'x \<Rightarrow> bool"
    and naturalGood excess :: "'x"
  assumes "nurtured naturalGood"
    "corrected excess"
    "\<forall> x. nurtured x \<longrightarrow> \<not> corrected x"
  shows "naturalGood \<noteq> excess"
  using assms by blast

lemma aristotles_analogy_of_excessive_desire_with_a_child_can_be_explained_by_its_increase_when_left_without_measure:
  fixes indulged strongerAppetite needsGuidance :: "'a \<Rightarrow> bool"
    and desire :: "'a"
  assumes "indulged desire"
    "\<forall> a. indulged a \<longrightarrow> strongerAppetite a"
    "\<forall> a. strongerAppetite a \<longrightarrow> needsGuidance a"
  shows "needsGuidance desire"
  by (rule unchecked_desire_can_grow_by_being_indulged[where desire=desire and indulgedWithoutMeasure=indulged and strongerAppetite=strongerAppetite and needsGuidance=needsGuidance]) (use assms in auto)+

lemma a_comparison_with_one_feature_of_childhood_does_not_predicate_the_compared_vice_of_each_child:
  fixes analogousInOneRespect :: "'x \<Rightarrow> 'x \<Rightarrow> bool"
    and childFeature excessiveDesire :: "'x"
  assumes "analogousInOneRespect childFeature excessiveDesire"
    "childFeature \<noteq> excessiveDesire"
  shows "\<not> (\<forall> x y. analogousInOneRespect x y \<longrightarrow> x = y)"
  using assms by blast

lemma an_appetite_can_be_natural_in_kind_while_what_is_sought_exceeds_the_quantity_required_by_nature:
  fixes naturalInKind :: "'a \<Rightarrow> bool"
    and amount need :: "'a \<Rightarrow> nat"
    and choice :: "'a"
  assumes "naturalInKind choice"
    "need choice < amount choice"
  shows "naturalInKind choice \<and> \<not> (\<forall> a. naturalInKind a \<longrightarrow> amount a \<le> need a)"
  using assms by (metis not_less)

lemma nurturing_the_persons_natural_good_leaves_room_to_correct_an_immature_judgment:
  fixes oughtNurture needsGuidance :: "'x \<Rightarrow> bool"
    and naturalGood immatureJudgment :: "'x"
  assumes "oughtNurture naturalGood"
    "needsGuidance immatureJudgment"
    "naturalGood \<noteq> immatureJudgment"
  shows "\<exists> x y. x \<noteq> y \<and> oughtNurture x \<and> needsGuidance y"
  using assms by blast

end
