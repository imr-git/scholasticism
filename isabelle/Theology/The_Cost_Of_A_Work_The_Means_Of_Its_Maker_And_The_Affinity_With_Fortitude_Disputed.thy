theory The_Cost_Of_A_Work_The_Means_Of_Its_Maker_And_The_Affinity_With_Fortitude_Disputed
  imports The_Craft_Of_Making_And_The_Moral_Choice_Of_A_Work_Disputed
begin

lemma giving_liberality_the_matter_of_expenditure_excludes_magnificence_only_if_virtues_cannot_share_a_material_object:
  fixes concerns :: "'v \<Rightarrow> 'g \<Rightarrow> bool"
    and liberality magnificence :: "'v"
    and expense :: "'g"
  assumes "concerns liberality expense"
    "liberality \<noteq> magnificence"
    "\<forall> v w g. concerns v g \<longrightarrow> concerns w g \<longrightarrow> v = w"
  shows "\<not> concerns magnificence expense"
  by (rule excluding_external_goods_from_liberality_requires_that_two_distinct_virtues_cannot_concern_the_same_material_thing[where justice=liberality and liberality=magnificence and wealth=expense and concerns=concerns]) (use assms in auto)+

lemma inclusion_of_the_magnificent_among_the_liberal_does_not_alone_transfer_which_act_is_principal:
  fixes magnificent liberal givesLiberally givingPrincipalAsMagnificent :: "'p \<Rightarrow> bool"
    and maker :: "'p"
  assumes "magnificent maker"
    "\<forall> p. magnificent p \<longrightarrow> liberal p"
    "\<forall> p. liberal p \<longrightarrow> givesLiberally p"
    "\<forall> p. magnificent p \<longrightarrow> givesLiberally p \<longrightarrow> givingPrincipalAsMagnificent p"
  shows "givingPrincipalAsMagnificent maker"
  using assms by blast

lemma a_costly_transfer_without_an_external_work_defeats_the_claim_that_every_large_outlay_is_a_magnificent_work:
  fixes largeOutlay externalWork :: "'a \<Rightarrow> bool"
    and presents :: "'a"
  assumes "largeOutlay presents"
    "\<not> externalWork presents"
  shows "\<not> (\<forall> a. largeOutlay a \<longrightarrow> externalWork a)"
  using assms by blast

lemma senecas_sufficiency_claim_can_coexist_with_the_need_for_external_means_for_a_particular_large_work:
  fixes hasHabit hasMeans canExecute :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "hasHabit person"
    "\<not> hasMeans person"
    "\<forall> p. canExecute p \<longrightarrow> hasMeans p"
  shows "hasHabit person \<and> \<not> canExecute person"
  by (rule a_person_can_have_the_habit_without_the_external_means_for_a_particular_large_work[where hasHabit=hasHabit and hasMeans=hasMeans and canDoThisWork=canExecute and person=person]) (use assms in auto)+

lemma aristotles_restriction_to_costly_works_leaves_room_for_other_uses_of_money_within_liberality:
  fixes liberal costly magnificent :: "'a \<Rightarrow> bool"
    and ordinary :: "'a"
  assumes "liberal ordinary"
    "\<not> costly ordinary"
    "\<forall> a. magnificent a \<longrightarrow> costly a"
  shows "\<exists> a. liberal a \<and> \<not> magnificent a"
  using assms by blast

lemma the_difficulty_of_a_great_outlay_can_belong_to_fortitude_while_money_is_shared_with_liberality:
  fixes concernsMoney greatScale alliedByDifficulty :: "'v \<Rightarrow> bool"
    and magnificence :: "'v"
  assumes "concernsMoney magnificence"
    "greatScale magnificence"
    "\<forall> v. greatScale v \<longrightarrow> alliedByDifficulty v"
  shows "\<exists> v. concernsMoney v \<and> alliedByDifficulty v"
  by (rule magnificence_adds_the_difficulty_of_scale_to_the_matter_of_liberality[where magnificence=magnificence and concernsMoney=concernsMoney and worksOnGreatScale=greatScale and alliedToFortitude=alliedByDifficulty]) (use assms in auto)+

lemma a_gift_made_from_an_ordered_love_of_money_can_be_liberal_without_financing_a_great_work:
  fixes expressesOrderedUse orderedToGreatWork magnificentAsExpense :: "'a \<Rightarrow> bool"
    and gift :: "'a"
  assumes "expressesOrderedUse gift"
    "\<not> orderedToGreatWork gift"
    "\<forall> a. magnificentAsExpense a \<longrightarrow> orderedToGreatWork a"
  shows "\<exists> a. expressesOrderedUse a \<and> \<not> magnificentAsExpense a"
  using assms by blast

lemma a_gift_to_honor_a_city_can_also_be_an_expenditure_for_a_public_work:
  fixes gift contributesToPublicWork countsAsExpenseForWork :: "'a \<Rightarrow> bool"
    and transfer :: "'a"
  assumes "gift transfer"
    "contributesToPublicWork transfer"
    "\<forall> a. contributesToPublicWork a \<longrightarrow> countsAsExpenseForWork a"
  shows "\<exists> a. gift a \<and> countsAsExpenseForWork a"
  using assms by blast

lemma a_work_beyond_a_persons_resources_in_absolute_size_can_be_distinguished_from_one_great_for_its_kind_and_within_reach:
  fixes means measuredNeed largeNeed :: "nat"
  assumes "measuredNeed \<le> means"
    "means < largeNeed"
  shows "measuredNeed < largeNeed \<and> \<not> largeNeed \<le> means"
  using assms by arith

lemma an_affinity_with_justice_through_money_excludes_an_affinity_with_fortitude_only_under_a_uniqueness_rule:
  fixes concernsMoney alliedToJustice alliedToFortitude :: "'v \<Rightarrow> bool"
    and magnificence :: "'v"
  assumes "concernsMoney magnificence"
    "\<forall> v. concernsMoney v \<longrightarrow> alliedToJustice v"
    "\<forall> v. alliedToJustice v \<longrightarrow> \<not> alliedToFortitude v"
  shows "\<not> alliedToFortitude magnificence"
  by (rule the_money_objection_uses_a_principle_of_unique_affiliation[where magnificence=magnificence and concernsMoney=concernsMoney and alliedToJustice=alliedToJustice and alliedToFortitude=alliedToFortitude]) (use assms in auto)+

lemma an_exclusive_inference_from_expenditure_to_justice_would_require_all_affiliated_virtues_to_share_fortitudes_specific_matter:
  fixes directlyTreatsFear alliedToFortitude :: "'v \<Rightarrow> bool"
    and magnificence :: "'v"
  assumes "\<not> directlyTreatsFear magnificence"
    "\<forall> v. alliedToFortitude v \<longrightarrow> directlyTreatsFear v"
  shows "\<not> alliedToFortitude magnificence"
  using assms by blast

lemma the_comparison_with_one_who_knows_does_not_exclude_an_affinity_through_difficulty_unless_affinities_are_exclusive:
  fixes usesJudgment hasPrudentialLikeness alliedToFortitude :: "'v \<Rightarrow> bool"
    and magnificence :: "'v"
  assumes "usesJudgment magnificence"
    "\<forall> v. usesJudgment v \<longrightarrow> hasPrudentialLikeness v"
    "\<forall> v. hasPrudentialLikeness v \<longrightarrow> \<not> alliedToFortitude v"
  shows "\<not> alliedToFortitude magnificence"
  using assms by blast

lemma the_classification_of_magnificence_by_cicero_macrobius_and_andronicus_is_intelligible_from_its_lesser_arduous_matter:
  fixes treatsArduous lesserThanMortalDanger alliedToFortitude :: "'v \<Rightarrow> bool"
    and magnificence :: "'v"
  assumes "treatsArduous magnificence"
    "lesserThanMortalDanger magnificence"
    "\<forall> v. treatsArduous v \<longrightarrow> lesserThanMortalDanger v \<longrightarrow> alliedToFortitude v"
  shows "alliedToFortitude magnificence"
  by (rule the_difficulty_of_great_expenditure_explains_an_alliance_with_fortitude[where magnificence=magnificence and treatsArduous=treatsArduous and lesserThanMortalDanger=lesserThanMortalDanger and alliedToFortitude=alliedToFortitude]) (use assms in auto)+

lemma an_outlay_can_be_considered_as_due_to_another_and_as_supporting_a_great_work:
  fixes usesWealth dueToAnother supportsGreatWork :: "'a \<Rightarrow> bool"
    and outlay :: "'a"
  assumes "usesWealth outlay"
    "dueToAnother outlay"
    "supportsGreatWork outlay"
  shows "\<exists> a. usesWealth a \<and> dueToAnother a \<and> supportsGreatWork a"
  by (rule justice_and_magnificence_add_distinct_aspects_to_the_use_of_external_goods[where payment=outlay and usesWealth=usesWealth and dueToAnother=dueToAnother and supportsGreatWork=supportsGreatWork]) (use assms in auto)+

lemma distinct_matters_can_agree_in_difficulty_without_becoming_one_and_the_same_matter:
  fixes arduous :: "'m \<Rightarrow> bool"
    and expenditure fear :: "'m"
  assumes "arduous expenditure"
    "arduous fear"
    "expenditure \<noteq> fear"
  shows "\<not> (\<forall> a b. arduous a \<longrightarrow> arduous b \<longrightarrow> a = b)"
  using assms by blast

lemma the_scale_of_the_likely_loss_can_make_careful_comparison_of_cost_and_work_necessary:
  fixes highCostOfFailure carriesRisk needsCarefulAssessment :: "'a \<Rightarrow> bool"
    and project :: "'a"
  assumes "highCostOfFailure project"
    "\<forall> a. highCostOfFailure a \<longrightarrow> carriesRisk a"
    "\<forall> a. carriesRisk a \<longrightarrow> needsCarefulAssessment a"
  shows "needsCarefulAssessment project"
  by (rule a_great_undertaking_can_have_danger_from_what_failure_would_cost[where work=project and highCostOfFailure=highCostOfFailure and carriesRisk=carriesRisk and alliedByDifficulty=needsCarefulAssessment]) (use assms in auto)+

end
