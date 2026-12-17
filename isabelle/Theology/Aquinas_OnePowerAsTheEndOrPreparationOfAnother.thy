theory Aquinas_OnePowerAsTheEndOrPreparationOfAnother
  imports Aquinas_NaturalPropertiesTheirSourceAndTheirRecipient
begin

lemma a_temporal_condition_on_all_derivation_would_exclude_derivation_between_coeval_powers:
  fixes sense intellect :: "'kind"
    and begins :: "'kind \<Rightarrow> nat"
    and fromPower :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "begins sense = begins intellect"
    "\<forall> x y. fromPower x y \<longrightarrow> begins y < begins x"
  shows "\<not> fromPower sense intellect \<and> \<not> fromPower intellect sense"
  using assms by (metis less_irrefl)

lemma the_impossibility_of_an_accident_as_ultimate_subject_blocks_only_a_derivation_interpreted_as_inherence:
  fixes first second :: "'kind"
    and accident :: "'kind \<Rightarrow> bool"
    and subject origin :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "accident first \<and> accident second"
    "\<forall> x y. accident x \<longrightarrow> accident y \<longrightarrow> \<not> subject x y"
    "\<forall> x y. origin x y \<longrightarrow> subject x y"
  shows "\<not> subject first second \<and> \<not> origin first second"
  using assms by blast

lemma requiring_each_source_to_share_its_effects_species_would_exclude_derivation_among_powers_divided_as_different_species:
  fixes first second :: "'person"
    and species :: "'person \<Rightarrow> 'kind"
    and fromPower :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "species first \<noteq> species second"
    "\<forall> x y. fromPower x y \<longrightarrow> species x = species y"
  shows "\<not> fromPower first second \<and> first \<noteq> second"
  using assms by metis

lemma an_image_received_from_an_act_of_sense_supports_dependence_of_the_faculties_only_with_an_explanatory_bridge:
  fixes sensing image :: "'kind"
    and sense imagination :: "'person"
    and exerciseOf :: "'kind \<Rightarrow> 'person"
    and yields :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and depends :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "exerciseOf sensing = sense"
    "exerciseOf image = imagination"
    "yields sensing image"
    "\<forall> x y. yields x y \<longrightarrow> depends (exerciseOf y) (exerciseOf x)"
  shows "depends imagination sense \<and> (\<exists> x y. yields x y \<and> exerciseOf x = sense \<and> exerciseOf y = imagination)"
  using assms by metis

lemma a_common_first_source_can_account_for_a_later_power_through_an_antecedent_power_without_becoming_a_second_ultimate_source:
  fixes soul near far :: "'kind"
    and immediately dependsOn :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "immediately near soul"
    "immediately far near"
    "\<forall> x y. immediately x y \<longrightarrow> dependsOn x y"
    "\<forall> x y z. dependsOn x y \<longrightarrow> dependsOn y z \<longrightarrow> dependsOn x z"
    "\<forall> x. \<not> dependsOn x x"
  shows "(dependsOn far soul \<and> dependsOn near soul) \<and> near \<noteq> soul \<and> far \<noteq> near"
  using assms by metis

lemma sense_prepares_the_subject_for_intellect_while_intellect_is_the_end_for_which_sense_serves:
  fixes intellect sense :: "'kind"
    and forSakeOf prepares finalPrinciple receptivePrinciple :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "forSakeOf sense intellect"
    "prepares sense intellect"
    "\<forall> x y. forSakeOf x y \<longrightarrow> finalPrinciple y x"
    "\<forall> x y. prepares x y \<longrightarrow> receptivePrinciple x y"
    "\<not> forSakeOf intellect sense"
  shows "(finalPrinciple intellect sense \<and> receptivePrinciple sense intellect) \<and> sense \<noteq> intellect \<and> \<not> (\<forall> x y. forSakeOf x y \<longrightarrow> forSakeOf y x)"
  proof -
  note h = a_higher_power_can_be_an_end_and_a_lower_one_a_preparation[where intellect=intellect and sense=sense and forSakeOf=forSakeOf and prepares=prepares and finalPrinciple=finalPrinciple and receptivePrinciple=receptivePrinciple, OF assms(1-4)]
  show ?thesis using h assms by metis
qed

lemma the_dependence_of_a_power_on_another_can_have_no_temporal_gap_between_their_beginnings:
  fixes earlier later :: "'kind"
    and begins :: "'kind \<Rightarrow> nat"
    and results :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "results later earlier"
    "begins later = begins earlier"
  shows "(results later earlier \<and> begins later = begins earlier) \<and> \<not> (\<forall> x y. results x y \<longrightarrow> begins y < begins x)"
  using assms by (metis less_irrefl)

lemma surface_and_color_can_have_one_substantial_subject_while_the_surface_mediates_the_reception_of_color:
  fixes body surface color :: "'kind"
    and bearer :: "'kind \<Rightarrow> 'kind"
    and mediates :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "bearer surface = body"
    "bearer color = body"
    "mediates surface color"
    "body \<noteq> surface"
  shows "(bearer color = bearer surface \<and> mediates surface color) \<and> bearer color \<noteq> surface \<and> \<not> (\<forall> x y. mediates x y \<longrightarrow> bearer y = x)"
  using assms by metis

lemma a_difference_between_more_and_less_perfect_powers_is_compatible_with_an_order_from_the_more_perfect_to_the_less:
  fixes lower higher :: "'kind"
    and rank :: "'kind \<Rightarrow> nat"
    and ordered :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "rank lower < rank higher"
    "ordered lower higher"
  shows "(lower \<noteq> higher \<and> ordered lower higher) \<and> \<not> (\<forall> x y. ordered x y \<longrightarrow> rank x = rank y)"
  using assms by (metis less_irrefl)

end
