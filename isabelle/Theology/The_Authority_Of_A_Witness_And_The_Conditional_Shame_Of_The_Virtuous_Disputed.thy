theory The_Authority_Of_A_Witness_And_The_Conditional_Shame_Of_The_Virtuous_Disputed
  imports Undeserved_Reproach_The_Witness_Of_Acts_And_Public_Opinion_Disputed
begin

lemma a_distant_witness_whose_judgment_is_especially_respected_can_weigh_more_than_a_nearer_observer:
  fixes moreWeight moreShame :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and respected familiar :: "'p"
  assumes "moreWeight respected familiar"
    "\<forall> x y. moreWeight x y \<longrightarrow> moreShame x y"
  shows "moreShame respected familiar"
  by (rule the_weight_given_to_a_witness_matters_to_shame[where judge=respected and passerby=familiar and greaterWeight=moreWeight and greaterShameBefore=moreShame]) (use assms in auto)+

lemma a_person_connected_by_a_shared_wrong_can_lack_the_disapproval_that_would_give_rise_to_fear_of_reproach:
  fixes linkedBySimilarPractice expectedToCondemn :: "'p \<Rightarrow> bool"
    and companion :: "'p"
  assumes "linkedBySimilarPractice companion"
    "\<not> expectedToCondemn companion"
  shows "\<not> (\<forall> p. linkedBySimilarPractice p \<longrightarrow> expectedToCondemn p)"
  using assms by blast

lemma a_wider_audience_can_increase_the_effect_of_a_strangers_testimony_even_when_friendship_would_limit_its_circulation:
  fixes largerAudience largerExpectedEffect :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and distant close :: "'p"
  assumes "largerAudience distant close"
    "\<forall> x y. largerAudience x y \<longrightarrow> largerExpectedEffect x y"
  shows "largerExpectedEffect distant close"
  using assms by blast

lemma the_risk_of_losing_a_first_favorable_judgment_can_make_a_new_acquaintance_a_significant_witness:
  fixes familiar valuedOutcomeAtStake reasonForConcern :: "'p \<Rightarrow> bool"
    and newAcquaintance :: "'p"
  assumes "\<not> familiar newAcquaintance"
    "valuedOutcomeAtStake newAcquaintance"
    "\<forall> p. valuedOutcomeAtStake p \<longrightarrow> reasonForConcern p"
  shows "\<exists> p. \<not> familiar p \<and> reasonForConcern p"
  using assms by blast

lemma ongoing_association_can_give_a_judgment_a_longer_lasting_effect_than_that_of_a_passing_stranger:
  fixes longerAssociation longerEffect greaterWeight :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and familiar stranger :: "'p"
  assumes "longerAssociation familiar stranger"
    "\<forall> x y. longerAssociation x y \<longrightarrow> longerEffect x y"
    "\<forall> x y. longerEffect x y \<longrightarrow> greaterWeight x y"
  shows "greaterWeight familiar stranger"
  using assms by blast

lemma sound_general_judgment_and_intimate_knowledge_of_particular_deeds_supply_different_grounds_for_weighting_a_witness:
  fixes generalRectitude particularKnowledge authoritative :: "'p \<Rightarrow> bool"
    and sage familiar :: "'p"
  assumes "generalRectitude sage"
    "particularKnowledge familiar"
    "\<forall> p. generalRectitude p \<longrightarrow> authoritative p"
    "\<forall> p. particularKnowledge p \<longrightarrow> authoritative p"
  shows "authoritative sage \<and> authoritative familiar"
  using assms by blast

lemma knowledge_of_a_shared_fault_can_remove_the_expectation_of_condemnation_despite_closeness:
  fixes familiar seesPracticeAsBase expectsReproachFrom :: "'p \<Rightarrow> bool"
    and associate :: "'p"
  assumes "familiar associate"
    "\<not> seesPracticeAsBase associate"
    "\<forall> p. expectsReproachFrom p \<longrightarrow> seesPracticeAsBase p"
  shows "\<exists> p. familiar p \<and> \<not> expectsReproachFrom p"
  using assms by blast

lemma wider_reputational_harm_is_a_consideration_of_effect_in_weighting_a_report:
  fixes widerHarm weighted moreShame :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and public privateObserver :: "'p"
  assumes "widerHarm public privateObserver"
    "\<forall> x y. widerHarm x y \<longrightarrow> weighted x y"
    "\<forall> x y. weighted x y \<longrightarrow> moreShame x y"
  shows "moreShame public privateObserver"
  by (rule the_weight_given_to_a_witness_matters_to_shame[where greaterWeight=weighted]) (use assms in blast)+

lemma the_loss_of_a_prior_good_opinion_and_the_obstruction_of_a_new_friendship_both_belong_to_the_effect_of_testimony:
  fixes losesGoodOpinion blocksRequestOrFriendship threatensValuedGood :: "'p \<Rightarrow> bool"
    and past future :: "'p"
  assumes "losesGoodOpinion past"
    "blocksRequestOrFriendship future"
    "\<forall> p. losesGoodOpinion p \<longrightarrow> threatensValuedGood p"
    "\<forall> p. blocksRequestOrFriendship p \<longrightarrow> threatensValuedGood p"
  shows "threatensValuedGood past \<and> threatensValuedGood future"
  using assms by blast

lemma the_prophetic_portrait_of_a_shameless_person_does_not_identify_every_person_without_present_shame_with_that_portrait:
  fixes feels wouldFeel :: "'p \<Rightarrow> bool"
    and virtuous shameless :: "'p"
  assumes "\<not> feels virtuous \<and> wouldFeel virtuous"
    "\<not> feels shameless \<and> \<not> wouldFeel shameless"
  shows "(\<exists> p. \<not> feels p \<and> wouldFeel p) \<and> (\<exists> p. \<not> feels p \<and> \<not> wouldFeel p)"
  by (rule the_absence_of_current_shame_can_have_opposite_explanations[where virtuous=virtuous and shameless=shameless and feelsShameNow=feels and wouldBeAshamedIfGuilty=wouldFeel]) (use assms in auto)+

lemma signs_that_others_associate_with_a_fault_can_draw_shame_even_when_the_person_does_not_have_that_fault:
  fixes appearsToHaveFault hasFault :: "'p \<Rightarrow> bool"
    and virtuous :: "'p"
  assumes "appearsToHaveFault virtuous"
    "\<not> hasFault virtuous"
  shows "\<not> (\<forall> p. appearsToHaveFault p \<longrightarrow> hasFault p)"
  using assms by blast

lemma the_undeserved_public_disgrace_of_a_virtuous_person_does_not_supply_a_deserving_fault:
  fixes blamed faithful culpable :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "faithful act \<and> blamed act"
    "\<forall> a. faithful a \<longrightarrow> \<not> culpable a"
  shows "\<not> (\<forall> a. blamed a \<longrightarrow> culpable a)"
  by (rule the_psalmists_undeserved_reproach_refutes_an_inference_from_public_disgrace_to_a_voluntary_fault[where act=act and blamed=blamed and faithful=faithful and culpable=culpable]) (use assms in auto)+

lemma the_inference_from_temperance_to_present_shame_requires_every_preparatory_part_to_be_currently_exercised:
  fixes temperate exercisesAllConditions feelsShame :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "temperate person"
    "\<forall> p. temperate p \<longrightarrow> exercisesAllConditions p"
    "\<forall> p. exercisesAllConditions p \<longrightarrow> feelsShame p"
  shows "feelsShame person"
  using assms by blast

lemma aristotles_exclusion_of_present_shame_in_the_fully_well_disposed_allows_a_real_conditional_aversion_to_wrongdoing:
  fixes actuallyFears wouldBeAshamed :: "'p \<Rightarrow> bool"
    and virtuous :: "'p"
  assumes "\<not> actuallyFears virtuous"
    "wouldBeAshamed virtuous"
  shows "\<not> (\<forall> p. wouldBeAshamed p \<longrightarrow> actuallyFears p)"
  using assms by blast

lemma fear_of_disgrace_can_require_both_recognition_of_the_evil_and_its_apprehended_difficulty: "\<exists>shame::bool \<Rightarrow> bool \<Rightarrow> bool. \<not> shame True False \<and> \<not> shame False True \<and> shame True True"
  by (rule exI[where x="(\<and>)"]) simp

lemma the_admonition_in_first_thessalonians_concerns_care_for_the_appearance_of_acts_as_well_as_true_faults:
  fixes appearsFaulty trulyFaulty toBeAvoided :: "'a \<Rightarrow> bool"
    and apparent :: "'a"
  assumes "appearsFaulty apparent"
    "\<not> trulyFaulty apparent"
    "\<forall> a. appearsFaulty a \<longrightarrow> toBeAvoided a"
  shows "\<exists> a. toBeAvoided a \<and> \<not> trulyFaulty a"
  using assms by blast

lemma an_initial_movement_of_shame_can_precede_the_judgment_that_a_reproach_is_undeserved:
  fixes feelsMovement endorsesCharge :: "'s \<Rightarrow> bool"
    and first considered :: "'s"
  assumes "feelsMovement first"
    "\<not> endorsesCharge considered"
    "first \<noteq> considered"
  shows "\<exists> x y. x \<noteq> y \<and> feelsMovement x \<and> \<not> endorsesCharge y"
  using assms by blast

lemma shame_can_have_a_preparatory_place_in_temperance_without_being_a_species_in_its_proper_matter: "temperate_relation Shame_At_Base_Acts = Temperate_Condition \<and> temperate_relation Shame_At_Base_Acts \<noteq> Temperate_Species"
  by simp

end
