theory Aquinas_TheClayOfGenesisTheMeasureOfAMixtureAndTheOrganOfTouch
  imports Aquinas_AdamsSoulTheSixDaysAndAugustinesConditionalProposal
begin

lemma the_greater_display_of_power_in_making_without_matter_does_not_decide_which_material_suits_the_work:
  fixes immediate formed :: "'method"
    and power fitness :: "'method \<Rightarrow> nat"
  assumes "power formed < power immediate"
    "fitness immediate < fitness formed"
  shows "immediate \<noteq> formed \<and> \<not> (\<forall> x y. power x < power y \<longrightarrow> fitness x \<le> fitness y)"
  using assms by (metis less_irrefl not_less)

lemma the_rank_assigned_to_the_heavens_does_not_establish_the_suitability_of_their_matter_for_sensation:
  fixes sky earth :: "'matter"
    and rank :: "'matter \<Rightarrow> nat"
    and passible suited :: "'matter \<Rightarrow> bool"
  assumes "rank earth < rank sky"
    "\<not> passible sky"
    "\<forall> m. suited m \<longrightarrow> passible m"
    "suited earth"
  shows "(suited earth \<and> \<not> suited sky) \<and> \<not> (\<forall> x y. rank x < rank y \<longrightarrow> suited x \<longrightarrow> suited y)"
  using assms by blast

lemma greater_subtlety_of_two_elements_alone_gives_no_rule_for_their_relative_quantity_in_a_body:
  fixes upper lower :: "'element"
    and subtle amount :: "'element \<Rightarrow> nat"
  assumes "subtle lower < subtle upper"
    "amount upper < amount lower"
  shows "\<not> (\<forall> x y. subtle x < subtle y \<longrightarrow> amount x \<le> amount y)"
  using assms by (metis not_less)

lemma a_name_derived_from_the_abundant_constituents_need_not_list_all_the_ingredients:
  fixes earth air :: "'element"
    and present named :: "'element \<Rightarrow> bool"
  assumes "present earth \<and> named earth"
    "present air \<and> \<not> named air"
  shows "(\<exists> e. present e \<and> named e) \<and> (\<exists> e. present e \<and> \<not> named e) \<and> \<not> (\<forall> e. present e \<longrightarrow> named e)"
  using assms by blast

lemma the_earth_in_genesis_is_attributed_to_the_body_while_the_breath_clause_has_a_different_referent:
  fixes body soul :: "'thing"
    and fromEarth madeByGod :: "'thing \<Rightarrow> bool"
  assumes "fromEarth body"
    "madeByGod body \<and> madeByGod soul"
    "\<not> fromEarth soul"
  shows "(madeByGod body \<and> fromEarth body) \<and> body \<noteq> soul \<and> \<not> (\<forall> x. madeByGod x \<longrightarrow> fromEarth x)"
  using assms by blast

lemma the_one_source_of_many_effects_and_the_minds_distinct_representations_of_them_exemplify_two_senses_of_containing_many_things:
  fixes first second :: "'effect"
    and cause :: "'effect \<Rightarrow> 'ground"
    and knownBy :: "'effect \<Rightarrow> 'form"
  assumes "cause first = cause second"
    "knownBy first \<noteq> knownBy second"
  shows "first \<noteq> second \<and> \<not> (\<forall> x y. cause x = cause y \<longrightarrow> knownBy x = knownBy y)"
  using assms by metis

lemma being_a_little_world_uses_material_membership_for_the_elements_and_likeness_for_the_heavens:
  fixes intellectual celestial elemental :: "'order"
    and shares resembles material :: "'order \<Rightarrow> bool"
  assumes "shares intellectual"
    "resembles celestial \<and> \<not> material celestial"
    "material elemental"
  shows "(shares intellectual \<and> resembles celestial \<and> material elemental) \<and> celestial \<noteq> elemental \<and> \<not> (\<forall> x. resembles x \<longrightarrow> material x)"
  using assms by blast

lemma equal_contributions_to_a_mixture_can_require_unequal_amounts_if_the_constituents_have_unequal_strength_per_unit:
  fixes strongAmount weakAmount :: "nat"
  assumes "0 < strongAmount"
    "strongAmount + strongAmount = weakAmount"
  shows "strongAmount < weakAmount \<and> \<not> weakAmount \<le> strongAmount"
  using assms by arith

lemma the_formation_of_a_body_from_created_matter_can_manifest_divine_creation_at_the_origin_of_that_matter:
  fixes origin forming :: "'work"
    and stuff :: "'matter"
    and produces uses :: "'work \<Rightarrow> 'matter \<Rightarrow> bool"
    and withoutMatter :: "'work \<Rightarrow> bool"
  assumes "produces origin stuff \<and> withoutMatter origin"
    "uses forming stuff"
    "\<forall> w m. uses w m \<longrightarrow> \<not> withoutMatter w"
  shows "(produces origin stuff \<and> uses forming stuff) \<and> (withoutMatter origin \<and> \<not> withoutMatter forming) \<and> origin \<noteq> forming"
  using assms by blast

lemma a_celestial_influence_and_a_material_piece_of_a_heavenly_body_are_distinct_in_the_proposed_cosmology:
  fixes light heaven :: "'thing"
    and body detachable entersMaterial acts :: "'thing \<Rightarrow> bool"
  assumes "\<not> body light"
    "\<not> detachable heaven \<and> acts heaven"
    "\<forall> x. entersMaterial x \<longrightarrow> body x \<and> detachable x"
  shows "(\<not> entersMaterial light \<and> \<not> entersMaterial heaven) \<and> acts heaven \<and> \<not> (\<forall> x. acts x \<longrightarrow> entersMaterial x)"
  using assms by blast

lemma touch_needs_an_interior_degree_of_its_own_quality_although_the_eye_can_be_receptive_without_its_own_color:
  fixes touch eye :: "'organ"
    and level :: "'organ \<Rightarrow> nat"
    and upper :: "nat"
    and colder hotter hasSensedQuality :: "'organ \<Rightarrow> bool"
  assumes "colder touch \<and> hotter touch"
    "\<forall> x. colder x \<longrightarrow> (\<exists> n. n < level x)"
    "\<forall> x. hotter x \<longrightarrow> (\<exists> n. level x < n \<and> n \<le> upper)"
    "hasSensedQuality touch \<and> \<not> hasSensedQuality eye"
  shows "(0 < level touch \<and> level touch < upper) \<and> touch \<noteq> eye \<and> \<not> (\<forall> x. \<not> hasSensedQuality x)"
  using a_tactile_organ_that_must_register_both_directions_of_change_cannot_be_fixed_at_either_extreme[where organ=touch and level=level and upper=upper and sensesColder=colder and sensesHotter=hotter, OF assms(1-3)] assms(4) by blast

lemma relative_abundance_and_accessibility_to_the_first_hearers_offer_distinct_reasons_for_the_selection_of_earth_and_water:
  fixes earth fire :: "'element"
    and present abundant accessible named :: "'element \<Rightarrow> bool"
  assumes "present earth \<and> abundant earth \<and> accessible earth"
    "present fire \<and> \<not> abundant fire \<and> \<not> accessible fire"
    "\<forall> e. abundant e \<longrightarrow> accessible e \<longrightarrow> named e"
    "\<forall> e. named e \<longrightarrow> abundant e \<or> accessible e"
  shows "(named earth \<and> \<not> named fire) \<and> (present fire \<and> \<not> (\<forall> e. present e \<longrightarrow> named e))"
  using assms by blast

end
