theory Aquinas_TheRibTheLoavesAndTheMeasureOfAnIncrease
  imports Aquinas_ACommonHumanRootKinshipAndTheFourReasonsForTheFirstUnion
begin

lemma a_fixed_amount_spread_into_a_wider_sheet_does_not_exemplify_growth_in_every_dimension:
  fixes width thickness :: "nat"
  assumes "0 < width"
    "0 < thickness"
  shows "(width + width) * thickness = width * (thickness + thickness) \<and> width < width + width \<and> thickness < thickness + thickness"
  using assms by (simp add: algebra_simps)

lemma excluding_both_addition_and_the_required_rarefaction_closes_the_two_physical_options_named_in_the_objection:
  fixes rib exterior :: "'material"
    and added expanded formed :: "bool"
    and more :: "'material \<Rightarrow> 'material \<Rightarrow> bool"
    and principal :: "'material \<Rightarrow> bool"
  assumes "principal rib"
    "added \<longrightarrow> more exterior rib"
    "\<forall> x y. more x y \<longrightarrow> \<not> principal y"
    "formed \<longrightarrow> added \<or> expanded"
    "\<not> expanded"
  shows "\<not> added \<and> \<not> formed"
  using an_external_majority_of_material_would_displace_the_rib_as_principal_source[where rib=rib and exterior=exterior and added=added and more=more and principal=principal, OF assms(1-3)] assms(4,5) by blast

lemma a_part_serving_a_further_work_need_not_be_expendable_before_that_work_or_required_after_it:
  fixes rib :: "'part"
    and forProduction essentialToIndividual idle :: "'part \<Rightarrow> bool"
  assumes "forProduction rib"
    "\<not> essentialToIndividual rib"
    "\<forall> p. forProduction p \<longrightarrow> \<not> idle p"
  shows "(\<not> idle rib \<and> \<not> essentialToIndividual rib) \<and> \<not> (\<forall> p. \<not> idle p \<longrightarrow> essentialToIndividual p)"
  using assms by blast

lemma the_absence_of_pain_before_sin_excludes_the_removal_only_if_the_removal_entails_pain_under_those_conditions:
  fixes removal :: "'event"
    and occurred inInnocence painful :: "'event \<Rightarrow> bool"
  assumes "inInnocence removal"
    "\<forall> e. inInnocence e \<longrightarrow> \<not> painful e"
  shows "(occurred removal \<longrightarrow> painful removal) \<longrightarrow> \<not> occurred removal"
  using assms by blast

lemma the_rib_named_in_genesis_can_be_the_material_of_the_work_without_being_its_efficient_agent:
  fixes god rib :: "'source"
    and formation :: "'work"
    and makes supplies :: "'source \<Rightarrow> 'work \<Rightarrow> bool"
  assumes "makes god formation \<and> supplies rib formation"
    "\<not> makes rib formation"
  shows "god \<noteq> rib \<and> \<not> (\<forall> x w. supplies x w \<longrightarrow> makes x w)"
  using assms by blast

lemma excluding_head_and_feet_under_the_two_rejected_relations_leaves_the_side_as_the_sign_of_companionship:
  fixes head foot side selected :: "'part"
    and dominates servesAsSlave :: "'part \<Rightarrow> bool"
  assumes "selected = head \<or> selected = foot \<or> selected = side"
    "dominates head"
    "servesAsSlave foot"
    "\<not> dominates selected \<and> \<not> servesAsSlave selected"
  shows "selected = side \<and> selected \<noteq> head \<and> selected \<noteq> foot"
  using the_side_is_the_fitting_sign_when_rule_and_servitude_are_both_excluded[where head=head and foot=foot and side=side and selected=selected and rule=dominates and servitude=servesAsSlave, OF assms] assms by metis

lemma the_two_signs_named_at_the_one_opened_side_can_share_a_source_while_having_distinct_sacramental_effects:
  fixes side :: "'source"
    and blood water :: "'sign"
    and redemption cleansing :: "'effect"
    and flows :: "'sign \<Rightarrow> 'source"
    and means :: "'sign \<Rightarrow> 'effect"
    and institutes :: "'source \<Rightarrow> 'sign \<Rightarrow> bool"
  assumes "flows blood = side \<and> flows water = side"
    "means blood = redemption \<and> means water = cleansing"
    "redemption \<noteq> cleansing"
    "institutes side blood \<and> institutes side water"
  shows "(flows blood = flows water \<and> blood \<noteq> water) \<and> (means blood \<noteq> means water \<and> institutes side blood \<and> institutes side water)"
  using the_opened_side_signifies_the_church_through_two_distinct_sacramental_effects[where christsSide=side and blood=blood and water=water and redemption=redemption and cleansing=cleansing and flowsFrom=flows and signifies=means and formsChurchThrough=institutes, OF assms] assms by metis

lemma the_hypothesis_of_more_dimensions_in_unchanged_material_satisfies_the_very_definition_of_rarefaction:
  fixes growth :: "'process"
    and moreSize constantMatter rarefied added :: "'process \<Rightarrow> bool"
  assumes "moreSize growth"
    "\<forall> p. \<not> added p \<longrightarrow> constantMatter p"
    "\<forall> p. constantMatter p \<longrightarrow> moreSize p \<longrightarrow> rarefied p"
    "\<not> rarefied growth"
  shows "\<not> (\<not> added growth \<and> moreSize growth) \<and> added growth"
  using assms by blast

lemma the_material_to_which_more_is_added_can_name_the_result_even_when_its_quantity_is_smaller:
  fixes initial extra :: "'portion"
    and amount :: "'portion \<Rightarrow> nat"
    and starting named :: "'portion \<Rightarrow> bool"
  assumes "starting initial \<and> \<not> starting extra"
    "amount initial < amount extra"
    "\<forall> p. named p \<longleftrightarrow> starting p"
  shows "(named initial \<and> \<not> named extra) \<and> \<not> (\<forall> x y. amount x < amount y \<longrightarrow> \<not> named x)"
  using assms by blast

lemma the_loss_of_something_needed_for_generation_can_leave_every_requirement_for_individual_integrity_satisfied:
  fixes rib :: "'part"
    and retained essential generative :: "'part \<Rightarrow> bool"
  assumes "\<not> retained rib"
    "generative rib"
    "\<forall> p. essential p \<longrightarrow> retained p"
  shows "(generative rib \<and> \<not> essential rib) \<and> \<not> (\<exists> p. essential p \<and> \<not> retained p)"
  using assms by blast

lemma the_painless_example_of_a_generative_separation_blocks_the_claim_that_separation_as_such_always_hurts:
  fixes seed removal :: "'event"
    and separation painless canBePainless :: "'event \<Rightarrow> bool"
  assumes "separation seed \<and> painless seed"
    "\<forall> e. painless e \<longrightarrow> canBePainless e"
    "canBePainless seed \<longrightarrow> canBePainless removal"
  shows "\<not> (\<forall> e. separation e \<longrightarrow> \<not> painless e) \<and> canBePainless removal"
  using assms by blast

end
