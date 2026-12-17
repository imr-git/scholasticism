theory Aquinas_ThePotenciesOfElementalAndHeavenlyMatterInAncientPhysics
  imports Aquinas_TwoSensesOfFormlessnessAndThreeKindsOfInitialDistinction
begin

lemma augustines_twofold_description_implies_a_single_material_substrate_only_if_every_corporeal_origin_is_identical_to_the_unformed_member:
  fixes celestial element unformed :: "'kind"
    and materialOf :: "'kind \<Rightarrow> 'kind"
    and bodily :: "'kind \<Rightarrow> bool"
  assumes "bodily celestial \<and> bodily element"
    "\<forall> x. bodily x \<longrightarrow> materialOf x = unformed"
  shows "materialOf celestial = materialOf element"
  using assms by metis

lemma the_common_genus_body_entails_common_matter_under_a_rule_read_physically_of_that_same_genus:
  fixes heaven earth :: "'kind"
    and genus materialOf :: "'kind \<Rightarrow> 'kind"
  assumes "genus heaven = genus earth"
    "\<forall> x y. genus x = genus y \<longrightarrow> materialOf x = materialOf y"
  shows "materialOf heaven = materialOf earth \<and> (materialOf heaven \<noteq> materialOf earth \<longrightarrow> \<not> (\<forall> x y. genus x = genus y \<longrightarrow> materialOf x = materialOf y))"
  using assms by blast

lemma a_single_actualizing_form_pointing_to_a_single_passive_principle_yields_one_matter_if_corporeity_is_that_very_form_in_every_body:
  fixes sky fire :: "'kind"
    and formOf potencyOf :: "'kind \<Rightarrow> 'kind"
  assumes "formOf sky = formOf fire"
    "\<forall> x y. formOf x = formOf y \<longrightarrow> potencyOf x = potencyOf y"
  shows "potencyOf sky = potencyOf fire"
  using assms by blast

lemma indistinguishability_by_actual_forms_would_identify_potencies_only_if_actual_forms_exhaust_every_way_to_distinguish_them:
  fixes upper lower :: "'kind"
    and actualDifference distinguishable :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<not> actualDifference upper lower"
    "\<forall> x y. distinguishable x y \<longrightarrow> actualDifference x y"
    "\<forall> x y. x \<noteq> y \<longrightarrow> distinguishable x y"
  shows "upper = lower"
  using assms by blast

lemma the_absence_of_reciprocal_transmutation_separates_the_two_material_principles_given_the_physical_rule_about_common_matter:
  fixes heaven element :: "'kind"
    and materialOf :: "'kind \<Rightarrow> 'kind"
    and converts :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> x y. materialOf x = materialOf y \<longrightarrow> converts x y \<and> converts y x"
    "\<not> (converts heaven element \<and> converts element heaven)"
  shows "materialOf heaven \<noteq> materialOf element"
  using assms by blast

lemma platos_makers_promise_of_indissolubility_leaves_a_naturally_dissoluble_composite_under_the_preserving_will:
  fixes heaven :: "'kind"
    and composite naturallyDissoluble preserved actuallyDissolves :: "'kind \<Rightarrow> bool"
  assumes "composite heaven"
    "\<forall> x. composite x \<longrightarrow> naturallyDissoluble x"
    "preserved heaven"
    "\<forall> x. preserved x \<longrightarrow> \<not> actuallyDissolves x"
  shows "(naturallyDissoluble heaven \<and> \<not> actuallyDissolves heaven) \<and> \<not> (\<forall> x. naturallyDissoluble x \<longrightarrow> actuallyDissolves x)"
  using assms by blast

lemma the_aristotelian_inference_from_circular_motion_to_natural_incorruptibility_requires_the_premises_about_contraries_and_generation:
  fixes heaven element :: "'kind"
    and circular hasContrary corruptible :: "'kind \<Rightarrow> bool"
  assumes "circular heaven"
    "\<forall> x. circular x \<longrightarrow> \<not> hasContrary x"
    "\<forall> x. corruptible x \<longrightarrow> hasContrary x"
    "corruptible element"
  shows "(\<not> corruptible heaven \<and> corruptible element) \<and> heaven \<noteq> element"
  using assms by blast

lemma retaining_one_actual_corporeal_substance_beneath_all_succeeding_forms_would_reduce_every_apparent_substantial_corruption_to_qualified_change:
  fixes generation :: "'kind"
    and retainsCorporeity sameSubstance alters substantial :: "'kind \<Rightarrow> bool"
  assumes "substantial generation"
    "\<forall> c. retainsCorporeity c \<longrightarrow> sameSubstance c"
    "\<forall> c. sameSubstance c \<longrightarrow> alters c"
    "\<forall> c. alters c \<longrightarrow> \<not> substantial c"
  shows "\<not> retainsCorporeity generation \<and> \<not> (\<forall> c. retainsCorporeity c)"
  proof -
  note h = a_persisting_original_substantial_form_would_make_each_later_form_an_accidental_modification_of_an_already_actual_substance[where birth=generation and sameSubstance=sameSubstance and accidental=alters and substantial=substantial, OF assms(1,3,4)]
  show ?thesis using h assms(2) by blast
qed

lemma a_material_potency_open_to_a_missing_elemental_form_would_place_privability_in_the_heavenly_subject_as_well:
  fixes sky element :: "'kind"
    and matterOf :: "'kind \<Rightarrow> 'kind"
    and canReceive hasOtherForm hasPrivation corruptible :: "'kind \<Rightarrow> bool"
  assumes "canReceive (matterOf element)"
    "\<not> hasOtherForm (matterOf sky)"
    "\<forall> m. canReceive m \<longrightarrow> \<not> hasOtherForm m \<longrightarrow> hasPrivation m"
    "\<forall> m. hasPrivation m \<longrightarrow> corruptible m"
    "\<not> corruptible (matterOf sky)"
  shows "matterOf sky \<noteq> matterOf element \<and> \<not> canReceive (matterOf sky)"
  proof -
  have n: "\<not> canReceive (matterOf sky)" using assms(2,3,4,5) by blast
  have d: "matterOf sky \<noteq> matterOf element" by (rule different_potencies_in_the_two_kinds_of_body[where heaven=sky and element=element and matterOf=matterOf and canReceiveSubstantialForm=canReceive, OF n assms(1)])
  show ?thesis using d n by blast
qed

lemma a_separate_mover_cannot_supply_the_only_sense_in_which_a_sensible_body_has_intrinsic_actuality:
  fixes heaven :: "'kind"
    and actual sensible pureForm intelligibleAlone intrinsicForm :: "'kind \<Rightarrow> bool"
  assumes "actual heaven \<and> sensible heaven"
    "\<forall> x. actual x \<longrightarrow> pureForm x \<or> intrinsicForm x"
    "\<forall> x. pureForm x \<longrightarrow> intelligibleAlone x"
    "\<forall> x. sensible x \<longrightarrow> \<not> intelligibleAlone x"
  shows "intrinsicForm heaven \<and> \<not> pureForm heaven"
  using assms by blast

lemma a_common_order_of_corporeal_creatures_does_not_identify_their_material_principles:
  fixes sky water :: "'kind"
    and material :: "'kind \<Rightarrow> 'kind"
    and orderOf :: "'kind \<Rightarrow> 'kind"
    and receives :: "'kind \<Rightarrow> bool"
  assumes "orderOf sky = orderOf water"
    "\<not> receives (material sky) \<and> receives (material water)"
  shows "(orderOf sky = orderOf water \<and> material sky \<noteq> material water) \<and> \<not> (\<forall> x y. orderOf x = orderOf y \<longrightarrow> material x = material y)"
  using assms by metis

lemma one_logical_genus_of_bodies_is_consistent_with_two_natural_classes_distinguished_by_corruptibility:
  fixes celestial earthly :: "'kind"
    and logical physical :: "'kind \<Rightarrow> 'kind"
    and corruptible :: "'kind \<Rightarrow> bool"
  assumes "logical celestial = logical earthly"
    "\<not> corruptible celestial \<and> corruptible earthly"
    "\<forall> x y. physical x = physical y \<longrightarrow> (corruptible x \<longleftrightarrow> corruptible y)"
  shows "(logical celestial = logical earthly \<and> physical celestial \<noteq> physical earthly) \<and> \<not> (\<forall> x y. logical x = logical y \<longrightarrow> physical x = physical y)"
  using assms by metis

lemma sharing_the_predicate_corporeal_gives_no_single_additional_form_distinct_from_the_forms_which_make_these_bodies_what_they_are:
  fixes sky water :: "'kind"
    and body :: "'kind \<Rightarrow> bool"
    and specific :: "'kind \<Rightarrow> 'kind"
  assumes "body sky \<and> body water"
    "specific sky \<noteq> specific water"
  shows "(body sky \<and> body water) \<and> \<not> (\<exists> f. f = specific sky \<and> f = specific water)"
  using assms by blast

lemma the_diverse_objects_of_sight_and_hearing_show_how_passive_capacities_can_be_distinguished_by_their_proper_acts:
  fixes sight hearing color sound :: "'kind"
    and properObject :: "'kind \<Rightarrow> 'kind"
  assumes "properObject sight = color"
    "properObject hearing = sound"
    "color \<noteq> sound"
  shows "sight \<noteq> hearing \<and> \<not> (\<forall> p q. properObject p = properObject q)"
  using assms by metis

end
