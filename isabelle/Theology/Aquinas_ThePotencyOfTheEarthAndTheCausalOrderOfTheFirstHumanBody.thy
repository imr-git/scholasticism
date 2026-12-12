theory Aquinas_ThePotencyOfTheEarthAndTheCausalOrderOfTheFirstHumanBody
  imports Aquinas_TheClayOfGenesisTheMeasureOfAMixtureAndTheOrganOfTouch
begin

lemma care_for_bodily_things_through_ministers_does_not_assign_to_the_minister_every_act_by_which_they_are_formed:
  fixes servant :: "'agent"
    and growth :: "'work"
    and disposes originates :: "'agent \<Rightarrow> 'work \<Rightarrow> bool"
  assumes "disposes servant growth"
    "\<not> originates servant growth"
  shows "(\<exists> x w. disposes x w \<and> \<not> originates x w) \<and> \<not> (\<forall> x w. disposes x w \<longrightarrow> originates x w)"
  using assms by blast

lemma the_exclusion_of_extreme_climates_does_not_make_a_temperate_climate_a_sufficient_cause_of_human_generation:
  fixes withParent withoutParent :: "'case"
    and temperate parent births :: "'case \<Rightarrow> bool"
  assumes "temperate withParent \<and> temperate withoutParent"
    "parent withParent \<and> \<not> parent withoutParent"
    "\<forall> x. births x \<longrightarrow> parent x"
    "births withParent"
  shows "(births withParent \<and> \<not> births withoutParent) \<and> \<not> (\<forall> x. temperate x \<longrightarrow> births x)"
  using assms by blast

lemma the_first_motion_of_a_natural_order_reaches_the_first_formation_only_under_an_unrestricted_claim_about_every_change:
  fixes formation :: "'change"
    and bodily natural fromHeaven :: "'change \<Rightarrow> bool"
  assumes "bodily formation"
    "\<forall> c. bodily c \<longrightarrow> natural c \<longrightarrow> fromHeaven c"
  shows "(natural formation \<longrightarrow> fromHeaven formation) \<and> (\<not> fromHeaven formation \<longrightarrow> \<not> (\<forall> c. bodily c \<longrightarrow> natural c))"
  using assms by blast

lemma a_causal_provision_for_two_possible_ways_of_forming_adam_need_not_determine_which_one_is_actual:
  fixes mature gradual :: "'effect"
    and foreseen occurs lower :: "'effect \<Rightarrow> bool"
  assumes "foreseen mature"
    "\<forall> e. foreseen e \<longrightarrow> occurs e"
    "lower gradual"
    "occurs mature \<longrightarrow> \<not> occurs gradual"
  shows "(occurs mature \<and> \<not> occurs gradual) \<and> \<not> (\<forall> e. lower e \<longrightarrow> occurs e)"
  using the_lower_causal_course_does_not_necessitate_the_first_mans_formation[where mature=mature and gradual=gradual and foreseen=foreseen and occurs=occurs and lower=lower, OF assms] assms(4) by blast

lemma creation_from_earth_and_return_to_earth_in_sirach_name_a_maker_and_a_material_without_identifying_them:
  fixes god earth human :: "'thing"
    and forms fromMatter returnsTo :: "'thing \<Rightarrow> 'thing \<Rightarrow> bool"
  assumes "forms god human \<and> fromMatter human earth"
    "returnsTo human earth"
    "god \<noteq> earth"
  shows "(forms god human \<and> fromMatter human earth \<and> returnsTo human earth) \<and> (\<exists> a m. forms a human \<and> fromMatter human m \<and> a \<noteq> m)"
  using assms by blast

lemma the_generation_of_a_material_composite_requires_a_preceding_material_form_on_the_natural_account:
  fixes pure :: "'agent"
    and composite :: "'effect"
    and generates :: "'agent \<Rightarrow> 'effect \<Rightarrow> bool"
    and materialForm :: "'agent \<Rightarrow> bool"
    and materialProduct :: "'effect \<Rightarrow> bool"
  assumes "materialProduct composite"
    "\<forall> a e. generates a e \<longrightarrow> materialProduct e \<longrightarrow> materialForm a"
    "\<not> materialForm pure"
  shows "\<not> generates pure composite \<and> \<not> (\<forall> e. materialProduct e \<longrightarrow> generates pure e)"
  using assms by blast

lemma the_absence_of_a_prior_human_parent_excludes_generation_while_leaving_the_material_of_the_first_body_available:
  fixes body clay :: "'thing"
    and ordinary direct :: "'thing \<Rightarrow> bool"
    and prior material :: "'thing \<Rightarrow> 'thing \<Rightarrow> bool"
  assumes "ordinary body \<or> direct body"
    "\<forall> b. ordinary b \<longrightarrow> (\<exists> p. prior p b)"
    "\<forall> p. \<not> prior p body"
    "material clay body"
  shows "(direct body \<and> material clay body) \<and> \<not> ordinary body"
  proof -
  note h = the_first_human_body_lacks_a_prior_human_generator[where firstBody=body and ordinaryGeneration=ordinary and directlyFormed=direct and priorOfKind=prior, OF assms(1-3)]
  show ?thesis using h assms(2-4) by blast
qed

lemma gathering_the_dust_at_resurrection_and_restoring_life_assign_different_acts_to_the_respective_agents:
  fixes angel god :: "'agent"
    and gathers raises :: "'agent \<Rightarrow> bool"
  assumes "gathers angel"
    "raises god"
    "\<forall> a. raises a \<longrightarrow> a = god"
    "angel \<noteq> god"
  shows "(gathers angel \<and> \<not> raises angel) \<and> raises god \<and> \<not> (\<forall> a. gathers a \<longrightarrow> raises a)"
  using assms by blast

lemma aristotles_human_parent_and_sun_jointly_contribute_on_a_model_in_which_celestial_power_alone_is_insufficient:
  fixes normal unseeded :: "'case"
    and parent sun generated :: "'case \<Rightarrow> bool"
  assumes "parent normal \<and> sun normal"
    "sun unseeded \<and> \<not> parent unseeded"
    "\<forall> x. generated x \<longleftrightarrow> (parent x \<and> sun x)"
  shows "(generated normal \<and> \<not> generated unseeded) \<and> \<not> (\<forall> x. sun x \<longrightarrow> generated x)"
  using assms by blast

lemma the_revival_of_the_dead_supplies_a_bodily_change_outside_the_proposed_universal_of_celestial_motion:
  fixes revival :: "'change"
    and bodily natural celestial :: "'change \<Rightarrow> bool"
  assumes "bodily revival \<and> \<not> celestial revival"
    "\<forall> x. bodily x \<longrightarrow> natural x \<longrightarrow> celestial x"
  shows "(bodily revival \<and> \<not> natural revival) \<and> \<not> (\<forall> x. bodily x \<longrightarrow> celestial x)"
  using assms by blast

lemma a_substrate_suitable_for_adams_body_can_be_available_when_no_preexisting_creature_has_the_active_power_to_form_it:
  fixes natural adam :: "'work"
    and passiveCapacity activeCapacity :: "'work \<Rightarrow> bool"
  assumes "passiveCapacity natural \<and> activeCapacity natural"
    "passiveCapacity adam \<and> \<not> activeCapacity adam"
  shows "(passiveCapacity natural \<and> activeCapacity natural) \<and> (passiveCapacity adam \<and> \<not> activeCapacity adam) \<and> natural \<noteq> adam \<and> \<not> (\<forall> w. passiveCapacity w \<longrightarrow> activeCapacity w)"
  using assms by blast

end
