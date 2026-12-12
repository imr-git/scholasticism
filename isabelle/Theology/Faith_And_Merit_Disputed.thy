theory Faith_And_Merit_Disputed
  imports Explicit_Belief_Disputed
begin

lemma believing_in_existence_and_reward_does_not_logically_include_explicit_trinitarian_belief:
  fixes believesExistence believesReward explicitTrinitarianFaith :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "believesExistence person \<and> believesReward person"
    "\<not> explicitTrinitarianFaith person"
  shows "\<not> (\<forall> p. believesExistence p \<longrightarrow> believesReward p \<longrightarrow> explicitTrinitarianFaith p)"
  using assms by blast

lemma prior_knowledge_of_god_as_creator_differs_from_a_manifestation_of_divine_fatherhood:
  fixes knowsCreator knowsFatherOfChrist :: "'p \<Rightarrow> bool"
    and hearer :: "'p"
  assumes "knowsCreator hearer"
    "\<not> knowsFatherOfChrist hearer"
  shows "\<not> (\<forall> p. knowsCreator p \<longrightarrow> knowsFatherOfChrist p)"
  using assms by blast

lemma the_concept_of_highest_goodness_can_be_formed_without_distinguishing_persons:
  fixes considersGoodness distinguishesPersons :: "'p \<Rightarrow> bool"
    and thinker :: "'p"
  assumes "considersGoodness thinker"
    "\<not> distinguishesPersons thinker"
  shows "\<exists> p. considersGoodness p \<and> \<not> distinguishesPersons p"
  using assms by blast

lemma the_plural_in_genesis_supplies_a_trinitarian_witness_under_the_proposed_reading:
  fixes hasPluralForm expressesPersons earlyWitness :: "'s \<Rightarrow> bool"
    and creationText :: "'s"
  assumes "hasPluralForm creationText"
    "earlyWitness creationText"
    "\<forall> s. hasPluralForm s \<longrightarrow> expressesPersons s"
  shows "\<exists> s. earlyWitness s \<and> expressesPersons s"
  using assms by blast

lemma requirements_present_at_every_stage_need_not_be_sufficient_at_every_stage:
  fixes commonContentsRequired additionalContentRequired :: "'t \<Rightarrow> bool"
    and later :: "'t"
  assumes "\<forall> t. commonContentsRequired t"
    "additionalContentRequired later"
  shows "(\<forall> t. commonContentsRequired t) \<and> \<not> (\<forall> t. \<not> additionalContentRequired t)"
  using assms by blast

lemma earlier_knowledge_among_teachers_is_compatible_with_later_public_manifestation:
  fixes knownToSomeTeachers publiclyManifest :: "'t \<Rightarrow> bool"
    and before after :: "'t"
  assumes "knownToSomeTeachers before \<and> \<not> publiclyManifest before"
    "publiclyManifest after"
  shows "(\<exists> t. knownToSomeTeachers t \<and> \<not> publiclyManifest t) \<and> (\<exists> t. publiclyManifest t)"
  using assms by blast

lemma knowledge_through_effects_and_beatific_vision_qualify_the_trinitarian_question_differently:
  fixes knowsThroughEffects seesGodInHimself apprehendsPersons :: "'p \<Rightarrow> bool"
    and traveler blessed :: "'p"
  assumes "knowsThroughEffects traveler \<and> \<not> apprehendsPersons traveler"
    "seesGodInHimself blessed"
    "\<forall> p. seesGodInHimself p \<longrightarrow> apprehendsPersons p"
  shows "(\<exists> p. knowsThroughEffects p \<and> \<not> apprehendsPersons p) \<and> apprehendsPersons blessed"
  using assms by blast

lemma if_whatever_precedes_charity_never_participates_in_it_then_faith_cannot_merit:
  fixes precedesCharity canMerit :: "'a \<Rightarrow> bool"
    and actOfFaith :: "'a"
  assumes "precedesCharity actOfFaith"
    "\<forall> a. precedesCharity a \<longrightarrow> \<not> canMerit a"
  shows "\<not> canMerit actOfFaith"
  using assms by blast

lemma the_objections_intermediate_case_needs_a_rule_carrying_the_property_of_both_extremes:
  fixes meritorious :: "'a \<Rightarrow> bool"
    and liesBetween :: "'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool"
    and opinion belief science :: "'a"
  assumes "liesBetween belief opinion science"
    "\<not> meritorious opinion \<and> \<not> meritorious science"
    "\<forall> x y z. liesBetween x y z \<longrightarrow> \<not> meritorious y \<longrightarrow> \<not> meritorious z \<longrightarrow> \<not> meritorious x"
  shows "\<not> meritorious belief"
  using assms by blast

lemma the_objections_dilemma_depends_on_identifying_sufficient_grounds_with_compulsion:
  fixes sufficientGrounds freeAssent rash meritorious :: "'a \<Rightarrow> bool"
    and belief :: "'a"
  assumes "sufficientGrounds belief \<or> \<not> sufficientGrounds belief"
    "\<forall> a. sufficientGrounds a \<longrightarrow> \<not> freeAssent a"
    "\<forall> a. \<not> sufficientGrounds a \<longrightarrow> rash a"
    "\<forall> a. meritorious a \<longrightarrow> freeAssent a \<and> \<not> rash a"
  shows "\<not> meritorious belief"
  using assms by blast

lemma receiving_the_promises_by_faith_supports_merit_given_the_passages_interpretation:
  fixes obtainsPromisesByFaith meritsByBelieving :: "'p \<Rightarrow> bool"
    and saint :: "'p"
  assumes "obtainsPromisesByFaith saint"
    "\<forall> p. obtainsPromisesByFaith p \<longrightarrow> meritsByBelieving p"
  shows "\<exists> p. obtainsPromisesByFaith p \<and> meritsByBelieving p"
  using assms by blast

lemma a_disposition_prior_to_a_form_can_act_under_it_after_its_arrival:
  fixes faithPresent charityPresent canActFromCharity :: "'t \<Rightarrow> bool"
    and before after :: "'t"
  assumes "faithPresent before \<and> \<not> charityPresent before"
    "faithPresent after \<and> charityPresent after"
    "\<forall> t. faithPresent t \<longrightarrow> charityPresent t \<longrightarrow> canActFromCharity t"
  shows "(\<exists> t. faithPresent t \<and> \<not> charityPresent t) \<and> canActFromCharity after"
  using assms by blast

lemma the_choice_to_consider_a_proof_can_remain_voluntary_when_assent_to_it_is_compelled:
  fixes voluntary compelledByProof :: "'a \<Rightarrow> bool"
    and assent consideration :: "'a"
  assumes "compelledByProof assent"
    "\<forall> a. compelledByProof a \<longrightarrow> \<not> voluntary a"
    "voluntary consideration"
  shows "\<not> voluntary assent \<and> voluntary consideration"
  using assms by blast

lemma grounds_sufficient_for_belief_need_not_be_sufficient_for_demonstrative_knowledge:
  fixes adequateForBelief adequateForScience rash :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "adequateForBelief act"
    "\<not> adequateForScience act"
    "\<forall> a. adequateForBelief a \<longrightarrow> \<not> rash a"
  shows "\<exists> a. \<not> rash a \<and> \<not> adequateForScience a"
  using assms by blast

lemma the_extension_from_compelling_proof_to_any_reason_needs_a_further_premise:
  fixes compelling anySupport removesMerit diminishesMerit :: "'r \<Rightarrow> bool"
    and demonstration reason :: "'r"
  assumes "compelling demonstration"
    "anySupport reason"
    "\<forall> r. compelling r \<longrightarrow> removesMerit r"
    "\<forall> r s. removesMerit r \<longrightarrow> anySupport s \<longrightarrow> diminishesMerit s"
  shows "diminishesMerit reason"
  using assms by blast

lemma making_a_claim_more_apparent_would_reduce_merit_given_the_objections_two_comparisons:
  fixes providesReason reducesObscurity diminishesFaithAsVirtue reducesMerit :: "'r \<Rightarrow> bool"
    and explanation :: "'r"
  assumes "providesReason explanation"
    "\<forall> r. providesReason r \<longrightarrow> reducesObscurity r"
    "\<forall> r. reducesObscurity r \<longrightarrow> diminishesFaithAsVirtue r"
    "\<forall> r. diminishesFaithAsVirtue r \<longrightarrow> reducesMerit r"
  shows "reducesMerit explanation"
  using assms by blast

lemma an_inversion_rule_is_needed_to_infer_that_support_diminishes_merit_from_the_effect_of_opposition:
  fixes contrary :: "'r \<Rightarrow> 'r \<Rightarrow> bool"
    and increasesMerit diminishesMerit :: "'r \<Rightarrow> bool"
    and obstacle support :: "'r"
  assumes "contrary obstacle support"
    "increasesMerit obstacle"
    "\<forall> r s. contrary r s \<longrightarrow> increasesMerit r \<longrightarrow> diminishesMerit s"
  shows "diminishesMerit support"
  using assms by blast

lemma the_command_to_give_a_reason_supplies_a_case_of_permitted_reasoned_defense:
  fixes commanded givesReason diminishesMerit :: "'a \<Rightarrow> bool"
    and defense :: "'a"
  assumes "commanded defense \<and> givesReason defense"
    "\<forall> a. commanded a \<longrightarrow> \<not> diminishesMerit a"
  shows "\<not> (\<forall> a. givesReason a \<longrightarrow> diminishesMerit a)"
  using assms by blast

lemma reason_following_a_willing_assent_can_leave_its_motive_intact:
  fixes followsBelief manifestsReadiness diminishesThroughReluctance :: "'a \<Rightarrow> bool"
    and reasoning :: "'a"
  assumes "followsBelief reasoning"
    "\<forall> a. followsBelief a \<longrightarrow> manifestsReadiness a"
    "\<forall> a. manifestsReadiness a \<longrightarrow> \<not> diminishesThroughReluctance a"
  shows "\<not> diminishesThroughReluctance reasoning"
  using assms by (rule reasons_following_assent_can_manifest_readiness)

lemma removing_an_objection_to_possibility_need_not_demonstrate_the_revealed_claim:
  fixes rebutsImpossibility demonstratesTruth removesObjection :: "'r \<Rightarrow> bool"
    and defense :: "'r"
  assumes "rebutsImpossibility defense"
    "\<not> demonstratesTruth defense"
    "\<forall> r. rebutsImpossibility r \<longrightarrow> removesObjection r"
  shows "\<exists> r. removesObjection r \<and> \<not> demonstratesTruth r"
  using assms by blast

lemma opposition_can_manifest_readiness_without_every_agreeing_reason_diminishing_it:
  fixes agreesWithFaith preservesReadiness diminishesThroughReluctance :: "'r \<Rightarrow> bool"
    and support :: "'r"
  assumes "agreesWithFaith support"
    "preservesReadiness support"
    "\<forall> r. preservesReadiness r \<longrightarrow> \<not> diminishesThroughReluctance r"
  shows "\<not> (\<forall> r. agreesWithFaith r \<longrightarrow> diminishesThroughReluctance r)"
  using assms by blast

end
