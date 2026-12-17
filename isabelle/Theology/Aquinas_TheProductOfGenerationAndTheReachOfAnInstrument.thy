theory Aquinas_TheProductOfGenerationAndTheReachOfAnInstrument
  imports Aquinas_TheReachOfGovernmentAndTheAssignmentOfBodiesToMinisters
begin

lemma a_conception_affecting_the_living_body_to_which_the_soul_is_united_does_not_establish_unrestricted_effects_in_external_matter:
  fixes soul angel :: "'agent"
    and flesh :: "'body"
    and joined alters :: "'agent \<Rightarrow> 'body \<Rightarrow> bool"
    and strength :: "'agent \<Rightarrow> nat"
  assumes "joined soul flesh \<and> alters soul flesh"
    "\<not> joined angel flesh"
    "\<forall> x y. alters x y \<longrightarrow> joined x y"
    "strength soul < strength angel"
  shows "(alters soul flesh \<and> \<not> alters angel flesh) \<and> \<not> (\<forall> x y. strength x < strength y \<longrightarrow> alters x flesh \<longrightarrow> alters y flesh)"
  using assms by blast

lemma the_argument_from_the_lower_power_requires_a_comparison_of_active_capacities_and_transfer_of_the_mode_of_action:
  fixes fire angel :: "'agent"
    and activePower :: "'agent \<Rightarrow> nat"
    and bodily generatesByContact :: "'agent \<Rightarrow> bool"
  assumes "activePower fire < activePower angel"
    "generatesByContact fire"
    "\<not> bodily angel"
    "\<forall> x. generatesByContact x \<longrightarrow> bodily x"
  shows "(generatesByContact fire \<and> \<not> generatesByContact angel) \<and> \<not> (\<forall> x y. activePower x < activePower y \<longrightarrow> generatesByContact x \<longrightarrow> generatesByContact y)"
  using assms by blast

lemma the_living_flesh_and_the_bed_require_a_principle_beyond_undirected_heat_or_cutting_without_identifying_that_principle_as_an_angel:
  fixes flesh bed :: "'work"
    and nutrition art angel :: "'agent"
    and namedPrincipal :: "'work \<Rightarrow> 'agent"
  assumes "namedPrincipal flesh = nutrition \<and> namedPrincipal bed = art"
    "nutrition \<noteq> art"
    "angel \<noteq> nutrition \<and> angel \<noteq> art"
  shows "(namedPrincipal flesh \<noteq> namedPrincipal bed \<and> flesh \<noteq> bed) \<and> \<not> (angel = namedPrincipal flesh \<or> angel = namedPrincipal bed)"
  using assms by metis

lemma the_failed_command_in_egypt_distinguishes_the_limited_employment_of_visible_matter_from_obedience_to_every_request:
  fixes serpent gnats :: "'sign"
    and attempted accomplished :: "'sign \<Rightarrow> bool"
    and unrestricted :: "bool"
  assumes "accomplished serpent"
    "\<not> accomplished gnats"
    "attempted gnats"
    "unrestricted \<longrightarrow> (\<forall> x. attempted x \<longrightarrow> accomplished x)"
  shows "(accomplished serpent \<and> attempted gnats \<and> \<not> accomplished gnats) \<and> \<not> unrestricted \<and> serpent \<noteq> gnats"
  using the_failure_at_the_gnats_excludes_matter_obeying_the_magicians_at_every_command[where serpent=serpent and gnats=gnats and attempted=attempted and accomplished=accomplished and obeysAtEveryCommand=unrestricted, OF assms] assms by blast

lemma making_the_bronze_sphere_makes_a_composite_and_gives_no_separate_generation_of_the_spherical_form_or_the_preexisting_bronze:
  fixes bronze sphere shape :: "'item"
    and presupposed formalPrincipleOnly generated :: "'item \<Rightarrow> bool"
  assumes "presupposed bronze"
    "\<forall> x. presupposed x \<longrightarrow> \<not> generated x"
    "generated sphere"
    "formalPrincipleOnly shape"
    "\<forall> x. formalPrincipleOnly x \<longrightarrow> \<not> generated x"
  shows "(generated sphere \<and> \<not> generated bronze \<and> \<not> generated shape) \<and> sphere \<noteq> shape \<and> sphere \<noteq> bronze"
  using assms by metis

lemma a_bodily_generator_and_the_creator_can_produce_a_composite_on_distinct_grounds_which_do_not_belong_to_a_created_immaterial_agent:
  fixes fire god angel :: "'agent"
    and sameSpecies containsPower canGiveForm bodily :: "'agent \<Rightarrow> bool"
  assumes "sameSpecies fire"
    "\<not> sameSpecies god"
    "containsPower god"
    "\<forall> x. sameSpecies x \<longrightarrow> canGiveForm x"
    "\<forall> x. containsPower x \<longrightarrow> canGiveForm x"
    "\<forall> x. canGiveForm x \<longrightarrow> x = god \<or> bodily x"
    "angel \<noteq> god"
    "\<not> bodily angel"
  shows "(canGiveForm fire \<and> canGiveForm god \<and> \<not> canGiveForm angel) \<and> \<not> (\<forall> x. canGiveForm x \<longrightarrow> sameSpecies x)"
  using power_over_a_form_and_matter_and_likeness_in_species_supply_distinct_grounds_for_a_cause_to_produce_a_composite[where parent=fire and god=god and sameSpecies=sameSpecies and containsPower=containsPower and canGiveForm=canGiveForm, OF assms(1-5)] an_angel_cannot_immediately_impress_a_substantial_bodily_form[where angel=angel and god=god and bodilyAgent=bodily and directlyForms=canGiveForm, OF assms(6-8)] by blast

lemma a_reaction_of_the_sensitive_appetite_can_change_the_constitution_of_ones_own_body_by_reason_of_its_union_with_the_soul:
  fixes soul angel :: "'agent"
    and humanBody :: "'body"
    and joined directsAppetite reacts :: "'agent \<Rightarrow> 'body \<Rightarrow> bool"
  assumes "joined soul humanBody \<and> directsAppetite soul humanBody"
    "\<forall> a b. joined a b \<longrightarrow> directsAppetite a b \<longrightarrow> reacts a b"
    "\<not> joined angel humanBody"
    "\<forall> a b. reacts a b \<longrightarrow> joined a b"
  shows "(reacts soul humanBody \<and> \<not> reacts angel humanBody) \<and> soul \<noteq> angel"
  using assms by metis

lemma a_spirit_can_direct_the_bodily_agent_to_an_effect_which_the_agent_produces_in_its_own_mode:
  fixes angel fire :: "'agent"
    and result :: "'effect"
    and moves :: "'agent \<Rightarrow> 'agent \<Rightarrow> bool"
    and produces mediates :: "'agent \<Rightarrow> 'effect \<Rightarrow> bool"
  assumes "moves angel fire"
    "produces fire result"
    "\<forall> a b e. moves a b \<longrightarrow> produces b e \<longrightarrow> mediates a e"
    "\<not> produces angel result"
  shows "(produces fire result \<and> mediates angel result \<and> \<not> produces angel result) \<and> \<not> (\<forall> a e. mediates a e \<longrightarrow> produces a e)"
  using assms by blast

lemma the_cooks_control_of_a_particular_preparation_depends_on_fire_and_does_not_amount_to_immediate_command_of_matter:
  fixes prepared alone :: "'course"
    and regulated heated requiresFire cookedAsIntended byWish :: "'course \<Rightarrow> bool"
  assumes "regulated prepared \<and> \<not> regulated alone"
    "heated prepared \<and> heated alone"
    "\<forall> x. regulated x \<longrightarrow> heated x \<longrightarrow> cookedAsIntended x"
    "\<not> cookedAsIntended alone"
    "requiresFire prepared"
    "\<forall> x. byWish x \<longrightarrow> \<not> requiresFire x"
  shows "(cookedAsIntended prepared \<and> \<not> cookedAsIntended alone) \<and> \<not> byWish prepared \<and> \<not> (\<forall> x. heated x \<longrightarrow> cookedAsIntended x)"
  using assms by blast

end
