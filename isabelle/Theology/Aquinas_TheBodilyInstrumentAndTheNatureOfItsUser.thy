theory Aquinas_TheBodilyInstrumentAndTheNatureOfItsUser
  imports Aquinas_NaturalIncorruptibilityAndTheContinuedGiftOfBeing Lombard_Bodies_And_Orders_Arguments
begin

lemma origen_on_the_end_of_the_world_requires_bodily_subsistence_if_the_rational_creatures_survive_and_only_god_can_be_entirely_bodiless:
  fixes angel :: "'person"
    and endStage :: "'kind"
    and lives hasBody :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and rationalCreature naturallyEmbodied :: "'person \<Rightarrow> bool"
  assumes "lives angel endStage"
    "rationalCreature angel"
    "\<forall> x t. rationalCreature x \<longrightarrow> lives x t \<longrightarrow> hasBody x t"
    "\<forall> x. rationalCreature x \<longrightarrow> (\<forall> t. lives x t \<longrightarrow> hasBody x t) \<longrightarrow> naturallyEmbodied x"
  shows "(\<exists> x. hasBody x endStage) \<and> naturallyEmbodied angel"
  using assms by blast

lemma a_body_needed_to_assist_another_and_a_body_needed_to_acquire_ones_own_knowledge_have_different_extensions_in_bernards_sermon:
  fixes human angel god :: "'kind"
    and needsForLearning needsForService :: "'kind \<Rightarrow> bool"
  assumes "needsForLearning human \<and> needsForService human"
    "needsForService angel"
    "\<not> needsForLearning angel"
    "\<not> needsForService god"
  shows "(human \<noteq> angel \<and> angel \<noteq> god) \<and> \<not> (\<forall> x. needsForService x \<longrightarrow> needsForLearning x)"
  using assms by metis

lemma transfer_from_a_demons_aerial_body_to_a_good_angel_requires_treating_the_body_as_a_feature_of_their_shared_nature:
  fixes demon angel :: "'person"
    and nature :: "'person \<Rightarrow> 'kind"
    and aerial embodied :: "'person \<Rightarrow> bool"
  assumes "nature demon = nature angel"
    "aerial demon"
    "\<forall> x. aerial x \<longrightarrow> embodied x"
    "\<forall> x y. nature x = nature y \<longrightarrow> embodied x \<longrightarrow> embodied y"
  shows "embodied demon \<and> embodied angel"
  using assms by metis

lemma calling_the_messenger_a_rational_animal_yields_bodily_composition_if_the_term_has_its_literal_generic_sense:
  fixes herald :: "'kind"
    and calledAnimal animal embodied ensouled :: "'kind \<Rightarrow> bool"
  assumes "calledAnimal herald"
    "\<forall> x. calledAnimal x \<longrightarrow> animal x"
    "\<forall> x. animal x \<longrightarrow> embodied x \<and> ensouled x"
  shows "animal herald \<and> (embodied herald \<and> ensouled herald)"
  using assms by blast

lemma ascending_from_the_souls_life_to_the_angels_requires_counting_formal_vivification_as_a_perfection_transferable_to_the_higher_life:
  fixes soul angel :: "'kind"
    and higherThan :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and givesFormalLife lives :: "'kind \<Rightarrow> bool"
  assumes "lives soul \<and> givesFormalLife soul"
    "higherThan angel soul"
    "\<forall> x y. higherThan x y \<longrightarrow> lives y \<longrightarrow> givesFormalLife y \<longrightarrow> givesFormalLife x"
  shows "givesFormalLife soul \<and> givesFormalLife angel"
  using assms by blast

lemma dionysiuss_predication_of_incorporeality_supports_the_denial_of_a_natural_body_when_it_applies_to_the_whole_angel:
  fixes angel :: "'kind"
    and intellectual incorporealWhole naturalBody :: "'kind \<Rightarrow> bool"
  assumes "intellectual angel"
    "\<forall> x. intellectual x \<longrightarrow> incorporealWhole x"
    "\<forall> x. naturalBody x \<longrightarrow> \<not> incorporealWhole x"
  shows "incorporealWhole angel \<and> \<not> naturalBody angel"
  using assms by blast

lemma a_wingless_animal_refutes_the_universality_of_wings_while_the_analogy_alone_does_not_instantiate_a_bodiless_intellect:
  fixes runner :: "'kind"
    and animal winged intellect embodied :: "'kind \<Rightarrow> bool"
  assumes "animal runner \<and> \<not> winged runner"
    "\<forall> x. intellect x \<longrightarrow> embodied x"
  shows "\<not> (\<forall> x. animal x \<longrightarrow> winged x) \<and> \<not> (\<exists> x. intellect x \<and> \<not> embodied x)"
  using assms by blast

lemma the_imperfect_intellects_reliance_on_sense_and_the_priority_of_a_perfect_intellect_yield_two_distinct_subjects:
  fixes human :: "'kind"
    and imperfect perfect embodied learnsBySense :: "'kind \<Rightarrow> bool"
  assumes "imperfect human \<and> learnsBySense human"
    "\<forall> x. imperfect x \<longrightarrow> (\<exists> y. perfect y)"
    "\<forall> x. embodied x \<longrightarrow> learnsBySense x"
    "\<forall> x. perfect x \<longrightarrow> \<not> learnsBySense x"
  shows "\<exists> y. perfect y \<and> \<not> embodied y \<and> y \<noteq> human"
  using perfect_intellectual_substance_requires_no_natural_organ[where perfect=perfect and subsistsEmbodied=embodied and receivesFromSenses=learnsBySense] assms by metis

lemma a_creator_exalted_above_every_created_whole_cannot_be_the_worlds_constituent_soul:
  fixes god :: "'person"
    and world :: "'kind"
    and higher constituent worldSoul :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "higher god world"
    "\<forall> x w. worldSoul x w \<longrightarrow> constituent x w"
    "\<forall> x w. higher x w \<longrightarrow> \<not> constituent x w"
  shows "\<not> constituent god world \<and> \<not> worldSoul god world"
  using assms by blast

lemma bernards_two_open_accounts_of_ministry_agree_on_the_use_of_a_body_and_disagree_on_a_body_of_the_angels_own:
  fixes own assumed :: "'kind"
    and ministers hasNaturalBody :: "'kind \<Rightarrow> bool"
  assumes "ministers own \<and> hasNaturalBody own"
    "ministers assumed \<and> \<not> hasNaturalBody assumed"
  shows "(own \<noteq> assumed \<and> (\<exists> x. ministers x \<and> hasNaturalBody x)) \<and> \<not> (\<forall> x. ministers x \<longrightarrow> hasNaturalBody x)"
  using assms by metis

lemma a_messenger_may_use_a_visible_instrument_on_a_mission_and_dispense_with_that_instrument_afterward:
  fixes messenger :: "'person"
    and mission afterwards :: "'kind"
    and uses :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "uses messenger mission"
    "\<not> uses messenger afterwards"
  shows "mission \<noteq> afterwards \<and> \<not> (\<forall> x t. uses x t \<longrightarrow> (\<forall> u. uses x u))"
  using using_a_bodily_sign_does_not_establish_a_permanent_body_of_the_messenger[where angel=messenger and mission=mission and afterward=afterwards and usesBody=uses] assms by metis

lemma the_two_readings_of_augustines_conditional_both_leave_genesis_intact_but_only_one_affirms_an_aerial_body:
  fixes grant suspend :: "'kind"
    and aerial birds consistent :: "'kind \<Rightarrow> bool"
  assumes "aerial grant"
    "\<not> aerial suspend"
    "\<forall> w. birds w"
    "\<forall> w. birds w \<longrightarrow> aerial w \<longrightarrow> consistent w"
  shows "(birds grant \<and> birds suspend \<and> grant \<noteq> suspend) \<and> \<not> (\<forall> w. birds w \<longrightarrow> (aerial w \<longrightarrow> consistent w) \<longrightarrow> aerial w)"
  using augustines_conditional_accommodation_of_aerial_creatures_to_genesis_does_not_assert_the_hypothesis[where grant=grant and suspend=suspend and acceptAerial=aerial and birdsFromWater=birds and consistent=consistent] assms by metis

lemma gregorys_contrast_between_a_speaking_herald_and_a_visible_star_classifies_how_the_message_is_given:
  fixes herald star :: "'kind"
    and announces speaks givesVisibleSign :: "'kind \<Rightarrow> bool"
  assumes "announces herald \<and> speaks herald"
    "announces star \<and> givesVisibleSign star"
    "\<not> speaks star"
  shows "(herald \<noteq> star \<and> (\<exists> x. announces x \<and> givesVisibleSign x \<and> \<not> speaks x)) \<and> \<not> (\<forall> x. announces x \<longrightarrow> speaks x)"
  using assms by metis

lemma giving_life_as_an_efficient_cause_and_as_a_constituent_form_have_different_conditions_of_predication:
  fixes god soul angel :: "'kind"
    and efficient formalLife part complete :: "'kind \<Rightarrow> bool"
  assumes "efficient god"
    "complete god"
    "formalLife soul"
    "complete angel"
    "\<forall> x. formalLife x \<longrightarrow> part x"
    "\<forall> x. complete x \<longrightarrow> \<not> part x"
  shows "(part soul \<and> \<not> formalLife angel) \<and> \<not> (\<forall> x. efficient x \<longrightarrow> formalLife x)"
  using assms by blast

end
