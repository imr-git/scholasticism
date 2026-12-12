theory Aquinas_TheFiveBrothersAndTheFourGroundsOfIndividualKnowledge
  imports Aquinas_IsidoresForeknowledgeAndTheTwoGradesOfKnowledgeOfNaturalThings
begin

lemma the_loss_of_direct_singular_apprehension_by_abstraction_does_not_remove_every_intellectual_route:
  fixes person :: "'object"
    and directByAbstraction byImpression knownIntellectually :: "'object \<Rightarrow> bool"
  assumes "\<not> directByAbstraction person"
    "byImpression person"
    "\<forall> x. byImpression x \<longrightarrow> knownIntellectually x"
  shows "(knownIntellectually person \<and> \<not> directByAbstraction person) \<and> \<not> (\<forall> x. knownIntellectually x \<longrightarrow> directByAbstraction x)"
  using assms by blast

lemma lack_of_a_complete_account_of_a_species_can_coexist_with_recognition_of_a_particular_relative:
  fixes brother :: "'person"
    and kindOf :: "'person \<Rightarrow> 'kind"
    and relative recognized :: "'person \<Rightarrow> bool"
    and givesFullAccount :: "'kind \<Rightarrow> bool"
  assumes "relative brother"
    "\<forall> p. relative p \<longrightarrow> recognized p"
    "\<not> givesFullAccount (kindOf brother)"
  shows "recognized brother \<and> \<not> (\<forall> p. recognized p \<longrightarrow> givesFullAccount (kindOf p))"
  using assms by blast

lemma the_inference_from_one_known_individual_to_all_requires_equal_reasons_for_each_individual:
  fixes familiar stranger :: "'person"
    and related known :: "'person \<Rightarrow> bool"
  assumes "related familiar"
    "\<not> related stranger"
    "\<forall> p. known p \<longleftrightarrow> related p"
  shows "(\<exists> p. known p) \<and> \<not> (\<forall> p. known p) \<and> \<not> (\<forall> p. \<not> known p)"
  using some_singulars_are_known_without_a_universal_range_over_them[where familiar=familiar and stranger=stranger and determined=related and known=known, OF assms] by blast

lemma the_rich_mans_five_brothers_provide_individual_witnesses_without_identifying_everyone_on_earth:
  fixes brother :: "nat \<Rightarrow> 'person"
    and known :: "'person \<Rightarrow> bool"
    and stranger :: "'person"
  assumes "\<forall> i. i < 5 \<longrightarrow> known (brother i)"
    "\<forall> i j. i < 5 \<longrightarrow> j < 5 \<longrightarrow> brother i = brother j \<longrightarrow> i = j"
    "\<not> known stranger"
  shows "(\<exists> x y. x \<noteq> y \<and> known x \<and> known y) \<and> \<not> (\<forall> x. known x)"
  proof -
  have first: "known (brother 0)" and fifth: "known (brother 4)" using assms(1) by auto
  have different: "brother 0 \<noteq> brother 4" using assms(2)[rule_format, of 0 4] by auto
  show ?thesis using first fifth different assms(3) by blast
qed

lemma participated_likenesses_of_individuating_principles_explain_why_the_other_route_can_reach_an_individual:
  fixes first second :: "'individual"
    and species :: "'individual \<Rightarrow> 'kind"
    and impression :: "'individual \<Rightarrow> 'mark"
  assumes "species first = species second"
    "impression first \<noteq> impression second"
  shows "first \<noteq> second \<and> \<not> (\<exists> makeMark. \<forall> x. makeMark (species x) = impression x)"
  using assms by metis

lemma each_of_four_determinate_relations_supplies_a_route_to_this_singular_without_extending_the_route_to_all_singulars:
  fixes relative stranger :: "'person"
    and prior affection kin ordained known :: "'person \<Rightarrow> bool"
  assumes "kin relative"
    "\<not> prior stranger \<and> \<not> affection stranger \<and> \<not> kin stranger \<and> \<not> ordained stranger"
    "\<forall> x. known x \<longleftrightarrow> prior x \<or> affection x \<or> kin x \<or> ordained x"
  shows "known relative \<and> \<not> known stranger \<and> \<not> (\<forall> x. known x)"
  using assms by blast

lemma a_prohibition_indexed_to_abstraction_applies_to_a_received_form_only_if_that_form_is_abstracted:
  fixes infused :: "'form"
    and abstracted identifies :: "'form \<Rightarrow> bool"
  assumes "\<forall> f. abstracted f \<longrightarrow> \<not> identifies f"
    "identifies infused"
  shows "\<not> abstracted infused \<and> \<not> (\<forall> f. \<not> identifies f)"
  using assms by blast

lemma a_determinate_link_can_select_one_person_without_selecting_every_other_instance_of_the_same_species:
  fixes relative stranger :: "'person"
    and species :: "'person \<Rightarrow> 'kind"
    and linked :: "'person \<Rightarrow> bool"
  assumes "species relative = species stranger"
    "linked relative"
    "\<not> linked stranger"
  shows "relative \<noteq> stranger \<and> \<not> (\<exists> rule. \<forall> p. linked p \<longleftrightarrow> rule (species p))"
  using assms by metis

lemma the_objection_fails_when_one_individual_has_a_relation_the_other_lacks:
  fixes knownOne unknownOne :: "'person"
    and determined known :: "'person \<Rightarrow> bool"
  assumes "determined knownOne"
    "\<not> determined unknownOne"
    "\<forall> x. known x \<longleftrightarrow> determined x"
  shows "\<not> ((\<exists> x. known x) \<longrightarrow> (\<forall> x. known x)) \<and> \<not> ((\<exists> x. \<not> known x) \<longrightarrow> (\<forall> x. \<not> known x))"
  using assms by blast

end
