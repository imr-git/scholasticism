theory Aquinas_WhyAquinasCallsNaturalPowersSeminalReasons
  imports Aquinas_TheActionOfOneBodyUponAnother Lombard_Rib_And_Immortality_Arguments
begin

lemma a_power_can_be_material_in_its_subject_while_its_exemplary_source_is_intelligible:
  fixes power ideal :: "'item"
    and fromIdeal :: "'item \<Rightarrow> 'item \<Rightarrow> bool"
    and inMatter intelligible :: "'item \<Rightarrow> bool"
  assumes "inMatter power \<and> \<not> intelligible power"
    "intelligible ideal \<and> fromIdeal power ideal"
  shows "(fromIdeal power ideal \<and> inMatter power \<and> power \<noteq> ideal) \<and> \<not> (\<forall> x y. fromIdeal x y \<longrightarrow> intelligible y \<longrightarrow> intelligible x)"
  using assms by metis

lemma the_thing_conveyed_to_a_place_can_be_a_body_even_when_its_efficacy_is_ascribed_to_a_power:
  fixes carrier power :: "'item"
    and contains :: "'item \<Rightarrow> 'item \<Rightarrow> bool"
    and transported active :: "'item \<Rightarrow> bool"
  assumes "transported carrier \<and> \<not> transported power"
    "contains carrier power \<and> active power"
  shows "(contains carrier power \<and> transported carrier \<and> active power \<and> carrier \<noteq> power) \<and> \<not> (\<forall> x y. contains x y \<longrightarrow> transported x \<longrightarrow> transported y)"
  using assms by metis

lemma the_passivity_of_prime_matter_does_not_rule_out_an_active_principle_in_a_formed_material_subject:
  fixes matter composite :: "'item"
    and material active :: "'item \<Rightarrow> bool"
  assumes "\<not> active matter"
    "material composite \<and> active composite"
  shows "(material composite \<and> composite \<noteq> matter) \<and> \<not> (\<forall> x. material x \<longrightarrow> \<not> active x)"
  using assms by metis

lemma an_extraordinary_effect_with_a_causal_explanation_beyond_the_seminal_course_distinguishes_the_extensions_of_the_two_names:
  fixes ordinary sign :: "'effect"
    and seminal causal :: "'effect \<Rightarrow> bool"
  assumes "seminal ordinary"
    "\<forall> e. seminal e \<longrightarrow> causal e"
    "causal sign \<and> \<not> seminal sign"
  shows "(causal ordinary \<and> causal sign \<and> ordinary \<noteq> sign) \<and> \<not> (\<forall> e. causal e \<longrightarrow> seminal e)"
  using assms by metis

lemma augustines_distinction_between_visible_seed_and_the_more_hidden_principle_excludes_identifying_the_two_by_visibility:
  fixes visibleSeed hiddenSource :: "'item"
    and apparent generative :: "'item \<Rightarrow> bool"
    and arisesFrom :: "'item \<Rightarrow> 'item \<Rightarrow> bool"
  assumes "apparent visibleSeed \<and> generative visibleSeed"
    "generative hiddenSource \<and> \<not> apparent hiddenSource"
    "arisesFrom visibleSeed hiddenSource"
  shows "(arisesFrom visibleSeed hiddenSource \<and> visibleSeed \<noteq> hiddenSource) \<and> \<not> (\<forall> x. generative x \<longrightarrow> apparent x)"
  using assms by metis

lemma borrowing_the_name_of_seed_from_living_generation_extends_the_name_to_a_common_relevant_power:
  fixes germ element :: "'item"
    and intrinsic livingGerm seminal :: "'item \<Rightarrow> bool"
  assumes "livingGerm germ \<and> intrinsic germ"
    "intrinsic element \<and> \<not> livingGerm element"
    "\<forall> x. intrinsic x \<longrightarrow> seminal x"
  shows "(seminal germ \<and> seminal element \<and> germ \<noteq> element) \<and> \<not> (\<forall> x. seminal x \<longrightarrow> livingGerm x)"
  using assms by metis

lemma the_seed_produced_by_a_plant_can_depend_on_primordial_powers_and_still_supply_the_immediate_source_for_a_later_offspring:
  fixes elements plant seed offspring :: "'item"
    and fromPower depends :: "'item \<Rightarrow> 'item \<Rightarrow> bool"
  assumes "fromPower plant elements"
    "fromPower seed plant"
    "fromPower offspring seed"
    "\<forall> x y. fromPower x y \<longrightarrow> depends x y"
    "\<forall> x y z. depends x y \<longrightarrow> depends y z \<longrightarrow> depends x z"
  shows "(depends seed elements \<and> depends offspring seed \<and> depends offspring elements) \<and> depends seed plant"
  using a_particular_seed_is_downstream_from_the_universal_created_powers[where elements=elements and parent=plant and seed=seed and powerFrom=fromPower and dependsOn=depends, OF assms(1,2,4,5)] assms(2-5) by blast

lemma derivation_from_an_ideal_can_explain_the_name_reason_without_imputing_an_act_of_reasoning_to_a_material_power:
  fixes power idea :: "'item"
    and derives :: "'item \<Rightarrow> 'item \<Rightarrow> bool"
    and ideal calledReason thinks :: "'item \<Rightarrow> bool"
  assumes "derives power idea \<and> ideal idea"
    "\<forall> x y. derives x y \<longrightarrow> ideal y \<longrightarrow> calledReason x"
    "\<not> thinks power"
  shows "(calledReason power \<and> \<not> thinks power) \<and> \<not> (\<forall> x. calledReason x \<longrightarrow> thinks x)"
  using assms by blast

lemma applying_a_bodily_part_that_bears_an_active_power_can_be_counted_as_applying_the_power_at_the_place_of_operation:
  fixes gardener :: "'agent"
    and seed :: "'item"
    and brings createsPower applies :: "'agent \<Rightarrow> 'item \<Rightarrow> bool"
    and capable :: "'item \<Rightarrow> bool"
  assumes "brings gardener seed"
    "capable seed"
    "\<forall> a x. brings a x \<longrightarrow> capable x \<longrightarrow> applies a x"
    "\<not> createsPower gardener seed"
  shows "(applies gardener seed \<and> \<not> createsPower gardener seed) \<and> \<not> (\<forall> a x. applies a x \<longrightarrow> createsPower a x)"
  using assms by blast

lemma using_seed_for_both_contributions_to_generation_defeats_the_premise_that_everything_called_seed_must_be_the_active_contribution:
  fixes first second :: "'contribution"
    and calledSeed active receptivePower :: "'contribution \<Rightarrow> bool"
  assumes "calledSeed first \<and> active first"
    "calledSeed second \<and> receptivePower second \<and> \<not> active second"
  shows "(active first \<and> receptivePower second \<and> first \<noteq> second) \<and> \<not> (\<forall> x. calledSeed x \<longrightarrow> active x)"
  using assms by metis

lemma a_miracle_can_exceed_natural_seminal_powers_while_remaining_within_the_divine_order_and_the_creatures_capacity_to_receive:
  fixes unusual ordinary :: "'effect"
    and ordered receptive seminal natural :: "'effect \<Rightarrow> bool"
  assumes "ordered unusual"
    "receptive unusual"
    "\<not> seminal unusual"
    "\<forall> e. natural e \<longrightarrow> seminal e"
    "natural ordinary"
  shows "(ordered unusual \<and> receptive unusual \<and> \<not> natural unusual) \<and> (seminal ordinary \<and> unusual \<noteq> ordinary) \<and> \<not> (\<forall> e. ordered e \<longrightarrow> seminal e)"
  using a_divinely_ordered_effect_can_exceed_the_course_fixed_in_created_causes[where formation=unusual and ordered=ordered and receptive=receptive and seminal=seminal and ordinary=natural, OF assms(1-4)] assms(1,3-5) by metis

end
