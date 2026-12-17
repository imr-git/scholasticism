theory Aquinas_EssencePowerAndTheActProperToEach
  imports Aquinas_ExistingAndUnderstandingWhatCanBe
begin

lemma naming_an_angel_mind_identifies_angel_and_faculty_only_if_the_name_denotes_each_in_the_same_way:
  fixes angel faculty :: "'kind"
    and namedMind :: "'kind \<Rightarrow> bool"
  assumes "namedMind angel \<and> namedMind faculty"
    "\<forall> x y. namedMind x \<longrightarrow> namedMind y \<longrightarrow> x = y"
  shows "angel = faculty \<and> (\<forall> x. namedMind x \<longrightarrow> x = angel)"
  using assms by blast

lemma an_additional_faculty_would_contradict_a_prohibition_on_any_simple_form_being_a_subject_of_accidents:
  fixes angel :: "'person"
    and essence faculty :: "'kind"
    and simple :: "'person \<Rightarrow> bool"
    and subjectOf :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "simple angel"
    "faculty \<noteq> essence \<longrightarrow> subjectOf angel faculty"
    "\<forall> x f. simple x \<longrightarrow> \<not> subjectOf x f"
  shows "faculty = essence \<and> \<not> subjectOf angel faculty"
  using assms by blast

lemma augustines_comparison_of_heaven_and_earth_requires_a_further_transfer_rule_to_identify_the_angels_power:
  fixes heaven matter :: "'kind"
    and proximity simplicity :: "'kind \<Rightarrow> nat"
    and ownPower :: "'kind \<Rightarrow> bool"
  assumes "proximity matter < proximity heaven"
    "\<forall> x y. proximity x < proximity y \<longrightarrow> simplicity x < simplicity y"
    "ownPower matter"
    "\<forall> x y. simplicity x < simplicity y \<longrightarrow> ownPower x \<longrightarrow> ownPower y"
  shows "simplicity matter < simplicity heaven \<and> ownPower heaven"
  using assms by blast

lemma the_general_name_celestial_power_can_extend_to_an_order_lacking_the_special_characteristic_of_the_order_of_powers:
  fixes lower orderOfPowers :: "'kind"
    and celestial hasPower namedPower special :: "'kind \<Rightarrow> bool"
  assumes "celestial lower \<and> celestial orderOfPowers"
    "\<forall> x. celestial x \<longrightarrow> hasPower x"
    "\<forall> x. hasPower x \<longrightarrow> namedPower x"
    "\<not> special lower \<and> special orderOfPowers"
  shows "(namedPower lower \<and> namedPower orderOfPowers) \<and> lower \<noteq> orderOfPowers \<and> \<not> (\<forall> x. namedPower x \<longrightarrow> special x)"
  using assms by metis

lemma three_considerations_of_an_angel_are_really_distinct_given_their_different_principles_and_the_persistence_of_the_subject_and_faculty:
  fixes essence faculty exercise :: "'person"
    and being knowing :: "'kind"
    and properAct :: "'person \<Rightarrow> 'kind"
    and present :: "'person \<Rightarrow> bool"
  assumes "properAct essence = being"
    "properAct faculty = knowing"
    "being \<noteq> knowing"
    "present essence \<and> present faculty"
    "\<not> present exercise"
  shows "essence \<noteq> faculty \<and> faculty \<noteq> exercise \<and> essence \<noteq> exercise"
  using distinct_acts_distinguish_essence_and_power[where essence=essence and capacity=faculty and being=being and intellection=knowing and actualization=properAct] assms by metis

lemma the_distinct_acts_of_existing_and_understanding_require_distinct_principles_when_each_power_has_its_proper_act:
  fixes angel essence faculty :: "'person"
    and being thinking properAct :: "'person \<Rightarrow> 'kind"
    and openInScope :: "'kind \<Rightarrow> bool"
  assumes "openInScope (thinking angel)"
    "\<not> openInScope (being angel)"
    "properAct essence = being angel"
    "properAct faculty = thinking angel"
  shows "(essence \<noteq> faculty \<and> properAct essence \<noteq> properAct faculty) \<and> thinking angel \<noteq> being angel"
  using the_openness_of_intellectual_operation_and_the_specific_determination_of_created_existence_yield_different_predicates[where angel=angel and being=being and thinking=thinking and openInScope=openInScope] distinct_acts_distinguish_essence_and_power[where essence=essence and capacity=faculty and being="being angel" and intellection="thinking angel" and actualization=properAct] assms by metis

lemma an_angel_can_be_denominated_mind_from_all_its_cognition_while_a_human_has_both_intellectual_and_sensory_cognition:
  fixes angel human :: "'person"
    and thought perception :: "'kind"
    and cognizes :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and intellectual :: "'kind \<Rightarrow> bool"
  assumes "\<forall> f. cognizes angel f \<longrightarrow> intellectual f"
    "cognizes human thought \<and> intellectual thought \<and> cognizes human perception \<and> \<not> intellectual perception"
  shows "(\<exists> f. cognizes human f \<and> intellectual f) \<and> \<not> (\<forall> f. cognizes human f \<longrightarrow> intellectual f) \<and> angel \<noteq> human"
  using assms by metis

lemma two_immaterial_forms_can_differ_as_subjects_of_accidents_when_only_one_is_pure_actuality:
  fixes god angel :: "'person"
    and faculty :: "'kind"
    and immaterial pure receptive :: "'person \<Rightarrow> bool"
    and subjectOf :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "immaterial god \<and> immaterial angel"
    "pure god"
    "\<forall> x. pure x \<longrightarrow> \<not> receptive x"
    "\<forall> x f. subjectOf x f \<longrightarrow> receptive x"
    "subjectOf angel faculty"
  shows "(\<not> subjectOf god faculty \<and> receptive angel) \<and> \<not> (\<forall> x f. immaterial x \<longrightarrow> \<not> subjectOf x f)"
  using assms by blast

lemma a_property_that_varies_between_members_of_one_species_cannot_follow_from_the_species_in_the_same_way:
  fixes first second :: "'kind"
    and species property :: "'kind \<Rightarrow> bool"
  assumes "species first \<and> species second"
    "property first \<and> \<not> property second"
  shows "first \<noteq> second \<and> \<not> (\<forall> x. species x \<longrightarrow> property x)"
  using assms by metis

lemma receptivity_for_substantial_being_and_capacity_for_an_accidental_operation_are_different_as_specified_by_their_acts:
  fixes materialPotency operativePower :: "'person"
    and substantialBeing intellectualAct :: "'kind"
    and properAct :: "'person \<Rightarrow> 'kind"
    and substantial :: "'kind \<Rightarrow> bool"
  assumes "properAct materialPotency = substantialBeing"
    "properAct operativePower = intellectualAct"
    "substantial substantialBeing \<and> \<not> substantial intellectualAct"
  shows "materialPotency \<noteq> operativePower \<and> substantialBeing \<noteq> intellectualAct"
  using distinct_acts_distinguish_essence_and_power[where essence=materialPotency and capacity=operativePower and being=substantialBeing and intellection=intellectualAct and actualization=properAct] assms by metis

end
