theory Aquinas_TheReachOfCommandAndTheUseOfCreatedThings
  imports Aquinas_TheNamingOfAnimalsAndTheTwoReadingsOfTheirFood
begin

lemma the_limit_on_an_angels_immediate_command_of_matter_also_limits_the_lower_human_power_under_the_stated_comparison:
  fixes alteration :: "'change"
    and humanCan holyAngelCan :: "'change \<Rightarrow> bool"
  assumes "\<not> holyAngelCan alteration"
    "\<forall> e. humanCan e \<longrightarrow> holyAngelCan e"
  shows "\<not> humanCan alteration \<and> \<not> (\<forall> e. humanCan e)"
  using assms by blast

lemma nutrition_growth_and_generation_can_operate_in_a_rational_subject_without_being_acts_under_its_command:
  fixes nutrition growth generation :: "'activity"
    and vegetative commanded :: "'activity \<Rightarrow> bool"
  assumes "vegetative nutrition \<and> vegetative growth \<and> vegetative generation"
    "\<forall> f. vegetative f \<longrightarrow> \<not> commanded f"
  shows "(\<not> commanded nutrition \<and> \<not> commanded growth \<and> \<not> commanded generation) \<and> \<not> (\<forall> f. vegetative f \<longrightarrow> commanded f)"
  using assms by blast

lemma use_of_the_suns_regular_course_is_available_without_power_to_reverse_it:
  fixes sun :: "'body"
    and useful altersAtWill divinePowerRequired :: "'body \<Rightarrow> bool"
  assumes "useful sun"
    "divinePowerRequired sun"
    "\<forall> b. divinePowerRequired b \<longrightarrow> \<not> altersAtWill b"
  shows "(useful sun \<and> \<not> altersAtWill sun) \<and> \<not> (\<forall> b. useful b \<longrightarrow> altersAtWill b)"
  using assms by blast

lemma the_enumeration_of_earthly_recipients_in_genesis_can_be_universal_in_its_range_and_leave_angels_outside_it:
  fixes angel beast :: "'being"
    and image withinGrant :: "'being \<Rightarrow> bool"
  assumes "image angel \<and> \<not> image beast"
    "\<forall> x. withinGrant x \<longleftrightarrow> \<not> image x"
  shows "(withinGrant beast \<and> \<not> withinGrant angel) \<and> \<not> (\<forall> x. withinGrant x)"
  using assms by blast

lemma sharing_sensation_with_an_animal_and_life_with_a_tree_gives_command_of_the_first_and_use_of_the_second_only_under_separate_rules:
  fixes animal plant :: "'being"
    and sensitive vegetative commandable usable :: "'being \<Rightarrow> bool"
  assumes "sensitive animal"
    "vegetative plant"
    "\<forall> x. sensitive x \<longrightarrow> commandable x"
    "\<forall> x. vegetative x \<longrightarrow> usable x"
    "\<forall> x. vegetative x \<longrightarrow> \<not> commandable x"
  shows "(commandable animal \<and> usable plant \<and> \<not> commandable plant) \<and> animal \<noteq> plant \<and> \<not> (\<forall> x. usable x \<longrightarrow> commandable x)"
  using use_and_command_are_different_modes_of_dominion[where animal=animal and tree=plant and sensitive=sensitive and purelyVegetative=vegetative and commandable=commandable and usable=usable, OF assms] by blast

lemma the_three_objections_exclude_nutritive_commands_and_arbitrary_material_or_celestial_change_without_excluding_use:
  fixes matter plant heaven :: "'being"
    and usable mutableAtWill obeysWord :: "'being \<Rightarrow> bool"
  assumes "usable matter \<and> usable plant \<and> usable heaven"
    "\<not> mutableAtWill matter \<and> \<not> obeysWord plant \<and> \<not> mutableAtWill heaven"
  shows "(usable matter \<and> \<not> mutableAtWill matter) \<and> (usable plant \<and> \<not> obeysWord plant) \<and> (usable heaven \<and> \<not> mutableAtWill heaven) \<and> \<not> (\<forall> x. usable x \<longrightarrow> mutableAtWill x)"
  using assms by blast

end
