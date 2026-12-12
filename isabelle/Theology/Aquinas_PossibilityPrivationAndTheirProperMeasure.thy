theory Aquinas_PossibilityPrivationAndTheirProperMeasure
  imports Aquinas_SimultaneityAndTheCausalityOfKnowledge
begin

lemma the_objection_from_truth_and_being_requires_truth_to_entail_present_actuality:
  fixes absent :: "'kind"
    and known trueOfObject actualNow :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. known x \<longrightarrow> trueOfObject x"
    "\<forall> x. trueOfObject x \<longrightarrow> actualNow x"
    "\<not> actualNow absent"
  shows "\<not> known absent"
  using assms by auto

lemma excluding_all_likeness_in_a_nonactual_case_would_exclude_its_knowledge:
  fixes candidate :: "'kind"
    and known bearsLikeness actualNow :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. known x \<longrightarrow> bearsLikeness x"
    "\<forall> x. \<not> actualNow x \<longrightarrow> \<not> bearsLikeness x"
    "\<not> actualNow candidate"
  shows "\<not> known candidate"
  using assms by auto

lemma making_every_object_of_knowledge_a_product_would_exclude_the_never_actual:
  fixes possibleCase :: "'kind"
    and known produced everActual :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. known x \<longrightarrow> produced x"
    "\<forall> x. produced x \<longrightarrow> everActual x"
    "\<not> everActual possibleCase"
  shows "\<not> known possibleCase"
  using assms by auto

lemma the_call_that_gives_life_supplies_a_case_known_before_its_present_realization:
  fixes promised :: "'kind"
    and called known actualNow :: "'kind \<Rightarrow> bool"
  assumes "called promised \<and> \<not> actualNow promised"
    "\<forall> x. called x \<longrightarrow> known x"
  shows "\<exists> x. known x \<and> \<not> actualNow x"
  using assms by auto

lemma a_past_or_future_actuality_and_a_never_realized_possibility_belong_to_distinct_modes_of_knowledge:
  fixes event alternative :: "'person"
    and anotherTime now :: "'kind"
    and actualAt :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and possible seen conceived :: "'person \<Rightarrow> bool"
  assumes "\<forall> x t. actualAt x t \<longrightarrow> seen x"
    "\<forall> x. possible x \<longrightarrow> conceived x"
    "\<forall> x. seen x \<longrightarrow> (\<exists> t. actualAt x t)"
    "actualAt event anotherTime \<and> \<not> actualAt event now"
    "possible alternative \<and> (\<forall> t. \<not> actualAt alternative t)"
  shows "(seen event \<and> \<not> actualAt event now) \<and> conceived alternative \<and> \<not> seen alternative"
  using vision_and_simple_intelligence[where actualAt=actualAt and possible=possible and seen=seen and conceived=conceived, OF assms(1,2,3)] assms(4,5) by blast

lemma a_true_attribution_of_potency_need_not_be_a_true_attribution_of_current_actuality:
  fixes possibleCase :: "'kind"
    and potential actualNow trueAsPossible trueAsActual :: "'kind \<Rightarrow> bool"
  assumes "potential possibleCase \<and> \<not> actualNow possibleCase"
    "\<forall> x. trueAsPossible x \<longleftrightarrow> potential x"
    "\<forall> x. trueAsActual x \<longleftrightarrow> actualNow x"
  shows "trueAsPossible possibleCase \<and> \<not> trueAsActual possibleCase"
  using assms by auto

lemma the_likeness_present_in_a_real_capacity_can_ground_knowledge_of_its_unactualized_effect:
  fixes candidate :: "'kind"
    and presentInPower bearsLikeness knownInPower actuallyExists :: "'kind \<Rightarrow> bool"
  assumes "presentInPower candidate \<and> \<not> actuallyExists candidate"
    "\<forall> x. presentInPower x \<longrightarrow> bearsLikeness x"
    "\<forall> x. bearsLikeness x \<longrightarrow> knownInPower x"
  shows "knownInPower candidate \<and> \<not> actuallyExists candidate"
  using assms by auto

lemma knowledge_of_an_unwilled_and_unpermitted_possible_need_not_issue_in_an_actual_event:
  fixes candidate :: "'kind"
    and knownPossible willed permitted happens :: "'kind \<Rightarrow> bool"
  assumes "knownPossible candidate \<and> \<not> willed candidate \<and> \<not> permitted candidate"
    "\<forall> x. happens x \<longrightarrow> willed x \<or> permitted x"
  shows "knownPossible candidate \<and> \<not> happens candidate"
  using assms by auto

lemma the_objection_applies_the_need_for_receptive_potency_to_every_knowledge_of_a_privation:
  fixes god :: "'kind"
    and knowsEvil knowsPrivation potentiallyReceives :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. knowsEvil x \<longrightarrow> knowsPrivation x"
    "\<forall> x. knowsPrivation x \<longrightarrow> potentiallyReceives x"
    "\<not> potentiallyReceives god"
  shows "\<not> knowsEvil god"
  using assms by auto

lemma a_dichotomy_of_causal_directions_would_exclude_knowledge_of_an_evil_caused_by_neither_route:
  fixes evil :: "'kind"
    and known causedByKnowledge causesKnowledge :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. known x \<longrightarrow> causedByKnowledge x \<or> causesKnowledge x"
    "\<not> causedByKnowledge evil \<and> \<not> causesKnowledge evil"
  shows "\<not> known evil"
  using assms by auto

lemma the_objection_requires_a_direct_likeness_or_corruptive_contrary_in_the_divine_essence:
  fixes evil :: "'kind"
    and knownByEssence resemblesEssence corruptivelyOpposesEssence :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. knownByEssence x \<longrightarrow> resemblesEssence x \<or> corruptivelyOpposesEssence x"
    "\<not> resemblesEssence evil \<and> \<not> corruptivelyOpposesEssence evil"
  shows "\<not> knownByEssence evil"
  using assms by auto

lemma the_rule_that_every_indirect_knowledge_is_imperfect_would_exclude_perfect_knowledge_of_evil:
  fixes evil :: "'kind"
    and divinelyKnown knownThroughAnother imperfectlyKnown :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. divinelyKnown x \<longrightarrow> knownThroughAnother x"
    "\<forall> x. knownThroughAnother x \<longrightarrow> imperfectlyKnown x"
    "\<forall> x. divinelyKnown x \<longrightarrow> \<not> imperfectlyKnown x"
  shows "\<not> divinelyKnown evil"
  using assms by auto

lemma the_exposure_of_sheol_and_destruction_yields_an_instance_of_divine_access_to_what_is_feared:
  fixes destruction :: "'kind"
    and exposed known :: "'kind \<Rightarrow> bool"
  assumes "exposed destruction"
    "\<forall> x. exposed x \<longrightarrow> known x"
  shows "\<exists> x. exposed x \<and> known x"
  using assms by auto

lemma perfect_knowledge_of_a_corruptible_good_reaches_its_possible_loss_through_that_good:
  fixes fault :: "'person"
    and privationOf knownThrough :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and goodKnown :: "'kind \<Rightarrow> bool"
    and evil :: "'person \<Rightarrow> bool"
  assumes "\<forall> x. evil x \<longrightarrow> (\<exists> g. goodKnown g \<and> privationOf x g)"
    "\<forall> x g. goodKnown g \<longrightarrow> privationOf x g \<longrightarrow> knownThrough x g"
    "evil fault"
  shows "\<exists> g. goodKnown g \<and> knownThrough fault g"
  using evil_known_as_a_privation[where privationOf=privationOf and knownThrough=knownThrough and goodKnown=goodKnown and evil=evil, OF assms(1,2), rule_format, of fault] assms(3) by blast

lemma knowledge_of_a_divisionless_point_by_removal_is_conditioned_on_the_human_mode_of_grasp:
  fixes divineMind :: "'kind"
    and possessesGood knowsLoss deficient learnsByOwnDeficiency :: "'kind \<Rightarrow> bool"
  assumes "possessesGood divineMind \<and> \<not> deficient divineMind"
    "\<forall> x. possessesGood x \<longrightarrow> knowsLoss x"
    "\<forall> x. learnsByOwnDeficiency x \<longrightarrow> deficient x"
  shows "knowsLoss divineMind \<and> \<not> learnsByOwnDeficiency divineMind"
  using assms by auto

lemma causing_the_good_through_which_an_evil_is_known_does_not_make_knowledge_cause_the_evil:
  fixes good evil :: "'kind"
    and causesGood known :: "'kind \<Rightarrow> bool"
    and privationOf :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "causesGood good \<and> \<not> causesGood evil"
    "privationOf evil good"
    "\<forall> x y. causesGood y \<longrightarrow> privationOf x y \<longrightarrow> known x"
  shows "known evil \<and> \<not> causesGood evil"
  using assms by auto

lemma opposition_to_a_created_effect_suffices_without_injury_to_the_divine_essence:
  fixes essence effect evil :: "'kind"
    and known :: "'kind \<Rightarrow> bool"
    and corrupts :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "known effect"
    "corrupts evil effect \<and> \<not> corrupts evil essence"
    "\<forall> x y. known y \<longrightarrow> corrupts x y \<longrightarrow> known x"
  shows "known evil \<and> \<not> corrupts evil essence"
  using assms by auto

lemma having_a_good_in_the_definition_of_a_privation_excludes_an_independent_positive_account:
  fixes evil :: "'kind"
    and isPrivation hasIndependentAccount knowableByItself :: "'kind \<Rightarrow> bool"
  assumes "isPrivation evil"
    "\<forall> x. isPrivation x \<longrightarrow> \<not> hasIndependentAccount x"
    "\<forall> x. knowableByItself x \<longrightarrow> hasIndependentAccount x"
  shows "\<not> knowableByItself evil"
  using assms by auto

end
