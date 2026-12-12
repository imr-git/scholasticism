theory Consecration_Reception_And_The_Unity_Of_The_Meal
  imports Aquinas_TertiaConfirmationAndEucharist Lombard_Eucharistic_Signs_And_Participation_Arguments Whose_Office_It_Is_To_Present_And_To_Confirm
begin

lemma calling_two_rites_perfective_would_exclude_one_only_if_their_entire_effects_were_identical:
  fixes confirmation eucharist :: "'r"
    and effect :: "'r \<Rightarrow> 'e"
    and sacrament :: "'r \<Rightarrow> bool"
  assumes "eucharist \<noteq> confirmation"
    "effect eucharist = effect confirmation"
    "sacrament confirmation"
    "\<forall> x y. sacrament x \<longrightarrow> sacrament y \<longrightarrow> effect x = effect y \<longrightarrow> x = y"
  shows "\<not> sacrament eucharist"
  using assms by blast

lemma the_common_description_of_perfection_leaves_growth_and_nourishment_distinct:
  fixes growth food :: "'r"
    and maturity nourishment :: "'e"
    and perfects :: "'r \<Rightarrow> bool"
    and effect :: "'r \<Rightarrow> 'e"
  assumes "perfects growth \<and> perfects food"
    "effect growth = maturity"
    "effect food = nourishment"
    "maturity \<noteq> nourishment"
  shows "(perfects growth \<and> perfects food) \<and> effect growth \<noteq> effect food"
  using assms by metis

lemma the_visible_species_cannot_fulfill_the_objections_efficacy_test_under_either_of_its_two_objects:
  fixes eucharist :: "'r"
    and causesTrueBody causesMysticalBody qualifies :: "'r \<Rightarrow> bool"
  assumes "\<forall> r. qualifies r \<longrightarrow> causesTrueBody r \<or> causesMysticalBody r"
    "\<not> causesTrueBody eucharist"
    "\<not> causesMysticalBody eucharist"
  shows "\<not> qualifies eucharist"
  using assms by blast

lemma the_analogy_with_baptismal_water_distinguishes_the_outward_species_from_the_principal_source_of_its_effect:
  fixes water species :: "'a"
    and active throughSource producesSource :: "'a \<Rightarrow> bool"
  assumes "active water"
    "active species"
    "\<forall> a. active a \<longrightarrow> throughSource a"
    "\<forall> a. throughSource a \<longrightarrow> \<not> producesSource a"
  shows "(throughSource water \<and> throughSource species) \<and> \<not> producesSource species"
  using assms by blast

lemma application_to_the_recipient_would_be_essential_for_completion_under_a_universalization_of_baptism_and_confirmation:
  fixes eucharist :: "'r"
    and rite completeOnlyInUse completeAtConsecration :: "'r \<Rightarrow> bool"
  assumes "\<forall> r. rite r \<longrightarrow> completeOnlyInUse r"
    "\<forall> r. completeOnlyInUse r \<longrightarrow> \<not> completeAtConsecration r"
    "completeAtConsecration eucharist"
  shows "\<not> rite eucharist"
  using assms by blast

lemma the_contained_body_and_signified_ecclesial_unity_distinguish_consecrated_presence_from_grace_in_the_recipient:
  fixes body unity :: "'r"
    and signifies contains :: "'r \<Rightarrow> bool"
  assumes "signifies body"
    "contains body"
    "signifies unity"
    "\<not> contains unity"
  shows "(signifies body \<and> contains body) \<and> (signifies unity \<and> \<not> contains unity) \<and> body \<noteq> unity"
  by (rule the_body_received_and_the_unity_signified_are_distinguished_by_sacramental_containment[where body=body and unity=unity and signifies=signifies and contains=contains, OF assms(1-4)])

lemma the_postcommunion_addresses_the_gift_received_under_the_description_of_a_sacrament:
  fixes gift :: "'r"
    and prayedOver calledSacrament :: "'r \<Rightarrow> bool"
  assumes "prayedOver gift"
    "\<forall> r. prayedOver r \<longrightarrow> calledSacrament r"
  shows "\<exists> r. prayedOver r \<and> calledSacrament r"
  using assms by blast

lemma the_plural_in_the_postcommunion_yields_multiple_sacraments_only_if_grammatical_number_counts_complete_rites:
  fixes prayer :: "'p"
    and plural severalRites :: "'p \<Rightarrow> bool"
  assumes "plural prayer"
    "\<forall> p. plural p \<longrightarrow> severalRites p"
  shows "severalRites prayer"
  using assms by blast

lemma the_same_postcommunion_uses_both_numbers_and_thus_requires_an_account_of_what_each_counts:
  fixes prayer :: "'p"
    and saysPlural saysSingular countsParts countsWhole :: "'p \<Rightarrow> bool"
  assumes "saysPlural prayer \<and> saysSingular prayer"
    "\<forall> p. saysPlural p \<longrightarrow> countsParts p"
    "\<forall> p. saysSingular p \<longrightarrow> countsWhole p"
  shows "countsParts prayer \<and> countsWhole prayer"
  using assms by blast

lemma multiplying_material_signs_multiplies_rites_if_the_sign_to_rite_assignment_is_injective:
  fixes bread wine :: "'s"
    and riteOf :: "'s \<Rightarrow> 'r"
  assumes "bread \<noteq> wine"
    "\<forall> x y. riteOf x = riteOf y \<longrightarrow> x = y"
  shows "riteOf bread \<noteq> riteOf wine"
  using assms by blast

lemma a_single_meal_can_unite_two_material_signs_without_erasing_their_distinction:
  fixes bread wine :: "'s"
    and nourishment :: "'e"
    and endOf :: "'s \<Rightarrow> 'e"
  assumes "endOf bread = nourishment"
    "endOf wine = nourishment"
    "bread \<noteq> wine"
  shows "(bread \<noteq> wine \<and> endOf bread = endOf wine) \<and> \<not> (\<forall> x y. endOf x = endOf y \<longrightarrow> x = y)"
proof -
  have meal: "bread \<noteq> wine \<and> endOf bread = endOf wine" by (rule food_and_drink_can_form_one_complete_meal_under_a_common_end[where food=bread and drink=wine and nourishment=nourishment and endOf=endOf, OF assms(1-3)])
  thus ?thesis by blast
qed

lemma two_consecrations_yield_two_sacraments_only_when_every_distinct_consecration_individuates_its_own_sacrament:
  fixes overBread overWine :: "'a"
    and completes :: "'a \<Rightarrow> 'r"
  assumes "overBread \<noteq> overWine"
    "\<forall> a b. completes a = completes b \<longrightarrow> a = b"
  shows "completes overBread \<noteq> completes overWine"
  using assms by blast

lemma two_consecratory_acts_can_belong_to_one_completed_eucharistic_rite:
  fixes first second :: "'a"
    and eucharist :: "'r"
    and completes :: "'a \<Rightarrow> 'r"
  assumes "first \<noteq> second"
    "completes first = eucharist"
    "completes second = eucharist"
  shows "completes first = completes second \<and> \<not> (\<forall> a b. completes a = completes b \<longrightarrow> a = b)"
  using assms by metis

lemma pauls_one_bread_and_one_body_ground_the_argument_for_the_unity_of_the_sign_through_resemblance:
  fixes first second :: "'p"
    and bread :: "'r"
    and ofOneBody :: "'p \<Rightarrow> bool"
    and shares :: "'p \<Rightarrow> 'r \<Rightarrow> bool"
    and signifiesUnity oneRite :: "'r \<Rightarrow> bool"
  assumes "first \<noteq> second"
    "shares first bread \<and> shares second bread"
    "\<forall> p. shares p bread \<longrightarrow> ofOneBody p"
    "signifiesUnity bread"
    "\<forall> r. signifiesUnity r \<longrightarrow> oneRite r"
  shows "(first \<noteq> second \<and> ofOneBody first \<and> ofOneBody second) \<and> oneRite bread"
  using assms by blast

end
