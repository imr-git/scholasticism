theory Aquinas_TheChildInPrisonAndTheThreeStepsOfIntellectualAscent
  imports Aquinas_AdamsOrdinaryApprehensionTheMirrorAndTheTwoSensesOfObscurity
begin

lemma the_prisoners_lack_of_experience_does_not_discredit_the_mothers_testimony_or_decide_how_adam_knew_the_angels:
  fixes mother child :: "'person"
    and sun :: "'thing"
    and experienced heard :: "'person \<Rightarrow> 'thing \<Rightarrow> bool"
    and existsOutside :: "'thing \<Rightarrow> bool"
  assumes "experienced mother sun \<and> existsOutside sun"
    "heard child sun \<and> \<not> experienced child sun"
  shows "(mother \<noteq> child \<and> existsOutside sun) \<and> \<not> (\<forall> p x. heard p x \<longrightarrow> \<not> experienced p x \<longrightarrow> \<not> existsOutside x)"
  using assms by blast

lemma removing_the_weight_of_a_corruptible_body_leaves_open_the_proportion_of_the_human_knowers_natural_object:
  fixes angelicEssence :: "'object"
    and impedes proportioned seen :: "'object \<Rightarrow> bool"
  assumes "\<not> impedes angelicEssence"
    "\<not> proportioned angelicEssence"
    "\<forall> x. seen x \<longrightarrow> proportioned x"
  shows "(\<not> impedes angelicEssence \<and> \<not> seen angelicEssence) \<and> \<not> (\<forall> x. \<not> impedes x \<longrightarrow> seen x)"
  using freedom_from_organic_damage_does_not_supply_every_proportion_needed_for_intellectual_reception[where superior=angelicEssence and damages=impedes and proportioned=proportioned and directlyGrasped=seen, OF assms] .

lemma a_rule_about_self_knowing_separate_intelligences_reaches_an_embodied_self_knower_only_with_a_further_premise:
  fixes angel human :: "'being"
    and intellect actual byEssence :: "'being \<Rightarrow> bool"
  assumes "intellect angel \<and> intellect human"
    "actual angel \<and> \<not> actual human"
    "\<forall> x. byEssence x \<longleftrightarrow> actual x"
  shows "(byEssence angel \<and> \<not> byEssence human) \<and> \<not> (\<forall> x. intellect x \<longrightarrow> byEssence x)"
  using a_common_intellectual_genus_does_not_make_the_mode_of_self_knowledge_common_to_an_angel_and_a_human[where angel=angel and human=human and intellectual=intellect and alreadyActual=actual and byEssence=byEssence, OF assms] .

lemma the_argument_from_the_same_nature_excludes_angelic_vision_to_the_extent_that_the_capacity_belongs_to_the_shared_embodied_mode:
  fixes adam later :: "'person"
    and naturalMode :: "'person \<Rightarrow> 'mode"
    and permits :: "'mode \<Rightarrow> bool"
    and canSee intact :: "'person \<Rightarrow> bool"
  assumes "naturalMode adam = naturalMode later"
    "\<forall> x. canSee x \<longleftrightarrow> permits (naturalMode x)"
    "\<not> canSee later"
    "intact adam \<and> \<not> intact later"
  shows "(\<not> canSee adam \<and> \<not> canSee later) \<and> adam \<noteq> later"
  using assms by metis

lemma the_two_embodied_states_share_the_use_of_phantasms_while_integrity_distinguishes_adam_from_the_present_state:
  fixes innocence fallen separated :: "'state"
    and embodied unimpeded fromImages :: "'state \<Rightarrow> bool"
  assumes "embodied innocence \<and> embodied fallen \<and> \<not> embodied separated"
    "unimpeded innocence \<and> \<not> unimpeded fallen"
    "\<forall> s. embodied s \<longrightarrow> fromImages s"
  shows "(fromImages innocence \<and> fromImages fallen) \<and> innocence \<noteq> separated \<and> \<not> (\<forall> s. fromImages s \<longrightarrow> unimpeded s)"
  using assms by blast

lemma the_ascent_from_an_object_to_an_operation_and_its_power_can_succeed_without_measuring_a_higher_intellect_by_the_human_power:
  fixes adam angel :: "'person"
    and hasObject knowsAct knowsPower embodied sufficient seesAngel :: "'person \<Rightarrow> bool"
    and angelKnowsSelf reachesDivine :: "'person \<Rightarrow> bool"
  assumes "hasObject adam"
    "\<forall> x. hasObject x \<longrightarrow> knowsAct x"
    "\<forall> x. knowsAct x \<longrightarrow> knowsPower x"
    "embodied adam"
    "\<forall> x. embodied x \<longrightarrow> \<not> sufficient x"
    "\<forall> x. seesAngel x \<longrightarrow> sufficient x"
    "angelKnowsSelf angel \<and> \<not> reachesDivine angel"
  shows "(knowsPower adam \<and> \<not> seesAngel adam) \<and> (angelKnowsSelf angel \<and> \<not> reachesDivine angel) \<and> \<not> (\<forall> x. knowsPower x \<longrightarrow> seesAngel x)"
  using knowledge_of_the_soul_is_an_insufficient_measure_for_angelic_essence[where adam=adam and perfectsAngelKnowledge=seesAngel and sufficientLikeness=sufficient and naturalEmbodied=embodied, OF assms(4,5,6)] assms(1,2,3,7) by blast

lemma the_greater_certainty_gregory_describes_can_distinguish_two_knowers_even_when_neither_has_an_intuition_of_angelic_essence:
  fixes adam later :: "'person"
    and certainty :: "'person \<Rightarrow> nat"
    and embodied sufficient sees :: "'person \<Rightarrow> bool"
  assumes "embodied adam \<and> embodied later"
    "\<forall> x. embodied x \<longrightarrow> \<not> sufficient x"
    "\<forall> x. sees x \<longrightarrow> sufficient x"
    "certainty later < certainty adam"
  shows "(certainty later < certainty adam \<and> \<not> sees adam) \<and> \<not> sees later \<and> adam \<noteq> later"
  using knowledge_of_the_soul_is_an_insufficient_measure_for_angelic_essence[where adam=adam and perfectsAngelKnowledge=sees and sufficientLikeness=sufficient and naturalEmbodied=embodied] assms by (metis conjunct1 conjunct2 less_irrefl)

lemma lack_of_proportion_to_an_angelic_essence_can_limit_two_embodied_knowers_although_only_one_is_weighed_down_by_the_body:
  fixes adam later :: "'person"
    and lacksProportion burdened sees :: "'person \<Rightarrow> bool"
  assumes "lacksProportion adam \<and> lacksProportion later"
    "\<not> burdened adam \<and> burdened later"
    "\<forall> x. lacksProportion x \<longrightarrow> \<not> sees x"
  shows "(\<not> sees adam \<and> \<not> sees later) \<and> (\<exists> x. \<not> sees x \<and> \<not> burdened x) \<and> \<not> (\<forall> x. \<not> sees x \<longrightarrow> burdened x)"
  using assms by blast

lemma a_lower_intelligence_can_know_a_higher_object_according_to_its_own_measure_without_equaling_the_objects_mode_in_itself:
  fixes below receiver above :: "'being"
    and measure :: "'being \<Rightarrow> nat"
    and receivedMode :: "'being \<Rightarrow> 'being \<Rightarrow> nat"
  assumes "measure below < measure receiver \<and> measure receiver < measure above"
    "\<forall> x. receivedMode receiver x = measure receiver"
  shows "(receivedMode receiver above < measure above \<and> measure below < receivedMode receiver below) \<and> \<not> (\<forall> x. receivedMode receiver x = measure x)"
  using assms by (metis conjunct1 conjunct2 less_irrefl)

end
