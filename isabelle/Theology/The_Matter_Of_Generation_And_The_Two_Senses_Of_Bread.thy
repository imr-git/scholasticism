theory The_Matter_Of_Generation_And_The_Two_Senses_Of_Bread
  imports Lombard_Eucharistic_Signs_And_Participation_Arguments Acting_Under_A_New_Condition_And_The_Loss_Of_The_Sign
begin

lemma the_absence_of_corruptible_matter_rules_out_generation_if_no_other_bearer_can_fill_its_role:
  fixes body :: "'e"
    and present corruptible source :: "'e \<Rightarrow> bool"
  assumes "\<forall> x. present x \<longrightarrow> x = body"
    "\<not> corruptible body"
    "\<forall> x. source x \<longrightarrow> present x \<and> corruptible x"
  shows "\<not> (\<exists> x. source x)"
  using assms by metis

lemma an_assigned_material_role_can_support_generation_even_where_the_original_matter_is_absent:
  fixes quantity :: "'e"
    and substituted generation fresh :: "'e \<Rightarrow> bool"
  assumes "substituted quantity"
    "\<forall> x. substituted x \<longrightarrow> generation x"
    "\<forall> x. substituted x \<longrightarrow> \<not> fresh x"
  shows "generation quantity \<and> \<not> fresh quantity"
  by (rule a_prior_miracle_can_establish_a_capacity_for_later_generation[where quantity=quantity and sustainedAsSubstitute=substituted and enablesGeneration=generation and requiresFreshMiracle=fresh, OF assms(1-3)])

lemma the_difference_between_the_categories_of_substance_and_accident_excludes_generation_only_under_a_same_genus_rule:
  fixes species product :: "'e"
    and genus :: "'e \<Rightarrow> 'g"
    and generatedFrom :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "genus species \<noteq> genus product"
    "\<forall> x y. generatedFrom x y \<longrightarrow> genus x = genus y"
  shows "\<not> generatedFrom species product"
  using assms by blast

lemma sharing_an_assigned_power_can_cross_a_categorical_difference_without_identifying_the_categories:
  fixes quantity matter :: "'e"
    and category :: "'e \<Rightarrow> 'k"
    and competence :: "'e \<Rightarrow> 'p"
  assumes "category quantity \<noteq> category matter"
    "competence quantity = competence matter"
  shows "competence quantity = competence matter \<and> \<not> (\<forall> x y. competence x = competence y \<longrightarrow> category x = category y)"
  using assms by blast

lemma the_two_products_objection_treats_substance_and_dimension_as_rival_outputs_of_a_single_capability:
  fixes generated dimensional generatesBoth :: "bool"
  assumes "generated \<longrightarrow> dimensional"
    "generated \<longrightarrow> dimensional \<longrightarrow> generatesBoth"
    "\<not> generatesBoth"
  shows "\<not> generated"
  using assms by blast

lemma one_recipient_with_two_distinct_powers_can_account_for_the_substance_and_dimensionality_of_the_result:
  fixes quantity :: "'e"
    and naturalDimension suppliedMatterPower :: "'p"
    and has :: "'e \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "has quantity naturalDimension"
    "has quantity suppliedMatterPower"
    "naturalDimension \<noteq> suppliedMatterPower"
  shows "\<exists> x p q. has x p \<and> has x q \<and> p \<noteq> q"
  using assms by blast

lemma seeing_ash_after_the_loss_of_the_earlier_appearance_supplies_evidence_for_a_sensible_successor:
  fixes ash :: "'e"
    and sensible successor :: "'e \<Rightarrow> bool"
  assumes "sensible ash"
    "successor ash"
  shows "\<not> (\<forall> x. sensible x \<longrightarrow> \<not> successor x)"
  using assms by blast

lemma there_is_no_stage_for_the_return_of_the_original_bread_if_its_presence_excludes_the_sign_and_its_existence_requires_its_own_appearances:
  fixes species body bread :: "'t \<Rightarrow> bool"
  assumes "\<forall> t. species t \<longrightarrow> body t"
    "\<forall> t. body t \<longrightarrow> \<not> bread t"
    "\<forall> t. bread t \<longrightarrow> species t"
  shows "\<not> (\<exists> t. bread t)"
  using assms by blast

lemma the_ambrosian_saying_would_exclude_bodily_nourishment_if_the_same_bread_were_meant_throughout:
  fixes mystical species :: "'e"
    and entersBody nourishes :: "'e \<Rightarrow> bool"
  assumes "\<not> entersBody mystical"
    "mystical = species"
    "\<forall> x. nourishes x \<longrightarrow> entersBody x"
  shows "\<not> nourishes species"
  using assms by metis

lemma the_retained_name_of_the_appearance_and_the_title_of_christ_as_living_bread_leave_ambroses_negative_claim_with_its_own_referent:
  fixes loaf cup :: "'e"
    and bread wine christ :: "'s"
    and formerly named :: "'e \<Rightarrow> 's \<Rightarrow> bool"
    and remains calledBread assimilated spirituallyFeeds :: "'s \<Rightarrow> bool"
  assumes "formerly loaf bread \<and> formerly cup wine"
    "\<forall> x s. formerly x s \<longrightarrow> named x s"
    "\<not> remains bread \<and> \<not> remains wine"
    "calledBread christ \<and> spirituallyFeeds christ"
    "\<not> assimilated christ"
  shows "(named loaf bread \<and> \<not> remains bread) \<and> (calledBread christ \<and> spirituallyFeeds christ \<and> \<not> assimilated christ) \<and> \<not> (\<forall> x s. named x s \<longrightarrow> remains s)"
proof -
  have names: "(named loaf bread \<and> \<not> remains bread) \<and> (named cup wine \<and> \<not> remains wine) \<and> \<not> (\<forall>x s. named x s \<longrightarrow> remains s)"
    by (rule the_names_of_bread_and_wine_can_remain_with_the_appearances_after_the_named_substances_have_ceased_to_remain[OF assms(1-3)])
  from names assms(4,5) show ?thesis by blast
qed

lemma what_does_not_already_constitute_the_eater_could_not_nourish_if_nutrition_required_prior_identity_of_the_material:
  fixes species :: "'e"
    and alreadyConstituent nourishes :: "'e \<Rightarrow> bool"
  assumes "\<not> alreadyConstituent species"
    "\<forall> x. nourishes x \<longrightarrow> alreadyConstituent x"
  shows "\<not> nourishes species"
  using assms by blast

lemma acquiring_the_form_of_the_eater_allows_food_to_become_a_constituent_that_it_was_not_before:
  fixes before after :: "'t"
    and food :: "'e"
    and constituent assimilated :: "'t \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "\<not> constituent before food"
    "assimilated after food"
    "\<forall> t x. assimilated t x \<longrightarrow> constituent t x"
  shows "constituent after food \<and> \<not> constituent before food \<and> before \<noteq> after"
  using assms by metis

lemma a_substance_only_rule_for_nutrition_would_leave_an_accident_with_no_nutritive_power:
  fixes sign :: "'e"
    and isSubstance canNourish :: "'e \<Rightarrow> bool"
  assumes "\<not> isSubstance sign"
    "\<forall> x. canNourish x \<longrightarrow> isSubstance x"
  shows "\<not> canNourish sign"
  using assms by blast

lemma the_power_assigned_to_the_species_can_explain_nutrition_without_reclassifying_the_species_as_substance:
  fixes species :: "'e"
    and powerOfSubstance isSubstance canNourish :: "'e \<Rightarrow> bool"
  assumes "powerOfSubstance species"
    "\<not> isSubstance species"
    "\<forall> x. powerOfSubstance x \<longrightarrow> canNourish x"
  shows "canNourish species \<and> \<not> (\<forall> x. canNourish x \<longrightarrow> isSubstance x)"
  using assms by blast

lemma the_pauline_argument_about_the_species_depends_on_identifying_the_drink_in_question_as_the_consecrated_offering:
  fixes cup :: "'d"
    and consecrated bodilyEffect nutritive :: "'d \<Rightarrow> bool"
  assumes "consecrated cup"
    "bodilyEffect cup"
    "\<forall> x. bodilyEffect x \<longrightarrow> nutritive x"
  shows "\<exists> x. consecrated x \<and> nutritive x"
  using assms by blast

lemma the_earlier_capacity_for_generation_supports_aquinas_account_of_nutrition_when_it_extends_to_the_substance_of_the_eater:
  fixes species eater :: "'e"
    and assimilates nourishes :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and canGenerateFoodTissue :: "'e \<Rightarrow> bool"
  assumes "canGenerateFoodTissue species"
    "\<forall> x. canGenerateFoodTissue x \<longrightarrow> assimilates x eater"
    "\<forall> x y. assimilates x y \<longrightarrow> nourishes x y"
  shows "nourishes species eater"
proof -
  have change: "assimilates species eater" using assms(1,2) by blast
  show ?thesis by (rule conversion_into_the_substance_of_the_eater_supplies_the_definition_of_nourishment[where species=species and eater=eater and assimilatedInto=assimilates and nourishes=nourishes, OF change assms(3)])
qed

end
