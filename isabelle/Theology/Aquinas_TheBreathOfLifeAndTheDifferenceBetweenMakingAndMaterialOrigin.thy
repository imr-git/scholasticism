theory Aquinas_TheBreathOfLifeAndTheDifferenceBetweenMakingAndMaterialOrigin
  imports Aquinas_ThePrayerForFiveBrothersMonicasSilenceAndSamuelsAppearance Lombard_Image_Soul_And_Paradise_Arguments
begin

lemma the_breath_in_genesis_would_require_divine_material_only_if_what_an_agent_emits_is_always_its_own_substance:
  fixes god human :: "'agent"
    and soul air :: "'thing"
    and emits ownMaterial :: "'agent \<Rightarrow> 'thing \<Rightarrow> bool"
  assumes "emits god soul"
    "emits human air \<and> \<not> ownMaterial human air"
  shows "((\<forall> x t. emits x t \<longrightarrow> ownMaterial x t) \<longrightarrow> ownMaterial god soul) \<and> \<not> (\<forall> x t. emits x t \<longrightarrow> ownMaterial x t)"
  using assms by blast

lemma calling_a_simple_form_an_act_does_not_remove_its_unrealized_capacity_to_know:
  fixes soul :: "'thing"
    and simple actualizes potential pureAct :: "'thing \<Rightarrow> bool"
  assumes "simple soul \<and> actualizes soul"
    "potential soul"
    "\<forall> t. pureAct t \<longrightarrow> \<not> potential t"
  shows "(simple soul \<and> actualizes soul \<and> \<not> pureAct soul) \<and> \<not> (\<forall> t. simple t \<longrightarrow> actualizes t \<longrightarrow> pureAct t)"
  using assms by blast

lemma ruling_out_composition_by_differences_would_establish_identity_only_if_every_distinction_used_such_a_difference:
  fixes god soul :: "'thing"
    and byConstituent :: "'thing \<Rightarrow> 'thing \<Rightarrow> bool"
  assumes "\<not> byConstituent god soul"
  shows "((\<forall> x y. x \<noteq> y \<longrightarrow> byConstituent x y) \<longrightarrow> god = soul) \<and> (god \<noteq> soul \<longrightarrow> \<not> (\<forall> x y. x \<noteq> y \<longrightarrow> byConstituent x y))"
  using assms by blast

lemma the_son_and_the_created_soul_give_augustines_distinction_between_being_from_the_divine_nature_and_being_made_by_god:
  fixes son soul :: "'thing"
    and madeByGod fromDivineNature sharesNature :: "'thing \<Rightarrow> bool"
  assumes "madeByGod soul"
    "\<not> sharesNature soul"
    "fromDivineNature son"
    "\<forall> t. fromDivineNature t \<longrightarrow> sharesNature t"
  shows "(sharesNature son \<and> \<not> fromDivineNature soul) \<and> (son \<noteq> soul \<and> \<not> (\<forall> t. madeByGod t \<longrightarrow> fromDivineNature t))"
  using assms by blast

lemma capacity_to_learn_reception_from_external_things_and_plurality_of_powers_supply_three_independent_tests_of_divine_substance:
  fixes soul god :: "'thing"
    and potential receptive plural :: "'thing \<Rightarrow> bool"
    and ofSubstance :: "'thing \<Rightarrow> 'thing \<Rightarrow> bool"
  assumes "potential soul"
    "\<not> potential god"
    "\<forall> x y. ofSubstance x y \<longrightarrow> (potential x \<longleftrightarrow> potential y)"
    "receptive soul"
    "\<not> receptive god"
    "plural soul"
    "\<not> plural god"
  shows "\<not> ofSubstance soul god \<and> \<not> (receptive soul \<longleftrightarrow> receptive god) \<and> \<not> (plural soul \<longleftrightarrow> plural god)"
  using a_potential_intellect_cannot_share_the_divine_substance[where soul=soul and god=god and sometimesPotential=potential and ofSubstance=ofSubstance, OF assms(1-3)] assms(4-7) by blast

lemma the_corporeal_first_principle_and_the_manichaeans_bound_light_require_a_common_material_nature:
  fixes soul light element :: "'thing"
    and bodily :: "'thing \<Rightarrow> bool"
    and fromElement partOf :: "'thing \<Rightarrow> 'thing \<Rightarrow> bool"
  assumes "\<not> bodily soul"
    "bodily element"
    "bodily light"
    "\<forall> x y. fromElement x y \<longrightarrow> bodily y \<longrightarrow> bodily x"
    "\<forall> x y. partOf x y \<longrightarrow> bodily y \<longrightarrow> bodily x"
  shows "(\<not> fromElement soul element \<and> \<not> partOf soul light) \<and> soul \<noteq> light"
  using assms by blast

lemma the_division_of_the_world_into_bodily_parts_does_not_entail_division_of_its_governing_principle_into_individual_minds:
  fixes human cosmos :: "'body"
    and principle :: "'body \<Rightarrow> 'mind"
    and bodilyPart mentalPart :: "'body \<Rightarrow> 'body \<Rightarrow> bool"
    and portions :: "'mind \<Rightarrow> 'mind \<Rightarrow> bool"
  assumes "bodilyPart human cosmos"
    "\<forall> x y. mentalPart x y \<longleftrightarrow> portions (principle x) (principle y)"
    "\<not> portions (principle human) (principle cosmos)"
  shows "(bodilyPart human cosmos \<and> \<not> mentalPart human cosmos) \<and> \<not> (\<forall> x y. bodilyPart x y \<longrightarrow> mentalPart x y)"
  using assms by blast

lemma genesis_can_name_the_lifegiving_act_of_a_spiritual_creator_and_even_a_human_breather_emits_air_acquired_from_elsewhere:
  fixes god human :: "'agent"
    and has :: "'agent \<Rightarrow> 'organ \<Rightarrow> bool"
    and givesLife usesOrgan exhales emittedOwnSubstance :: "'agent \<Rightarrow> bool"
  assumes "\<forall> organ. \<not> has god organ"
    "\<forall> x. usesOrgan x \<longrightarrow> (\<exists> organ. has x organ)"
    "givesLife god"
    "exhales human \<and> \<not> emittedOwnSubstance human"
  shows "(givesLife god \<and> \<not> usesOrgan god) \<and> \<not> (\<forall> x. exhales x \<longrightarrow> emittedOwnSubstance x)"
  using a_spiritual_creator_needs_no_bodily_organ_for_the_giving_of_life[where god=god and has=has and givesLife=givesLife and usesOrgan=usesOrgan, OF assms(1-3)] assms(4) by blast

lemma a_simple_essence_can_receive_its_act_of_being_while_pure_act_cannot_have_being_by_participation:
  fixes soul :: "'thing"
    and simple participates ownExistence pureAct :: "'thing \<Rightarrow> bool"
  assumes "simple soul \<and> participates soul"
    "\<forall> x. participates x \<longrightarrow> \<not> ownExistence x"
    "\<forall> x. pureAct x \<longrightarrow> ownExistence x"
  shows "(simple soul \<and> \<not> ownExistence soul \<and> \<not> pureAct soul) \<and> \<not> (\<forall> x. simple x \<longrightarrow> pureAct x)"
  using assms by blast

lemma the_differences_dividing_human_and_ass_do_not_require_another_pair_of_differences_to_distinguish_them:
  fixes human ass :: "'species"
    and rational irrational :: "'mark"
    and mark :: "'species \<Rightarrow> 'mark"
    and further :: "'mark \<Rightarrow> 'mark \<Rightarrow> bool"
  assumes "mark human = rational"
    "mark ass = irrational"
    "rational \<noteq> irrational"
    "\<not> further rational irrational"
  shows "(human \<noteq> ass \<and> rational \<noteq> irrational) \<and> \<not> (\<forall> x y. x \<noteq> y \<longrightarrow> further x y)"
  using assms by metis

end
