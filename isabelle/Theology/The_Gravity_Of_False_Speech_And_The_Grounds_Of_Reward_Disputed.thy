theory The_Gravity_Of_False_Speech_And_The_Grounds_Of_Reward_Disputed
  imports Scriptural_Testimony_Moral_Objects_And_Conditional_Promises_Disputed The_Principles_And_Consequences_Of_Charity_Disputed
begin

lemma a_universal_conclusion_from_the_psalm_and_wisdom_depends_on_the_scope_of_their_language_of_death:
  fixes lies deathOfSoul grave :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. lies a \<longrightarrow> deathOfSoul a"
    "\<forall> a. deathOfSoul a \<longrightarrow> grave a"
  shows "\<forall> a. lies a \<longrightarrow> grave a"
  using assms by blast

lemma extending_the_decalogues_prohibition_of_false_testimony_to_every_lie_is_the_decisive_premise:
  fixes lie breachesDecalogue mortal :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. lie a \<longrightarrow> breachesDecalogue a"
    "\<forall> a. breachesDecalogue a \<longrightarrow> mortal a"
  shows "\<forall> a. lie a \<longrightarrow> mortal a"
  using assms by blast

lemma the_inference_from_inequity_to_grave_fault_requires_that_the_term_exclude_venial_injustice:
  fixes lie faithBroken inequity venial :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. lie a \<longrightarrow> faithBroken a"
    "\<forall> a. faithBroken a \<longrightarrow> inequity a"
    "\<forall> a. inequity a \<longrightarrow> \<not> venial a"
  shows "\<forall> a. lie a \<longrightarrow> \<not> venial a"
  using assms by blast

lemma gregorys_account_yields_a_mortal_fault_only_if_temporal_reward_implies_forfeiture_of_an_eternal_one:
  fixes temporal eternalForfeited mortal :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "temporal act"
    "\<forall> a. temporal a \<longrightarrow> eternalForfeited a"
    "\<forall> a. eternalForfeited a \<longrightarrow> mortal a"
  shows "mortal act"
  using assms by blast

lemma extending_a_special_precept_of_the_perfect_to_every_speaker_requires_a_transfer_rule:
  fixes perfect graveInCase :: "'p \<Rightarrow> bool"
    and exemplar :: "'p"
  assumes "perfect exemplar"
    "\<forall> p. perfect p \<longrightarrow> graveInCase p"
    "\<forall> p q. graveInCase p \<longrightarrow> graveInCase q"
  shows "\<forall> q. graveInCase q"
  using assms by blast

lemma augustines_small_but_real_fault_supplies_a_counterexample_to_universal_mortal_gravity:
  fixes culpable grave mortal :: "'a \<Rightarrow> bool"
    and exampleAct :: "'a"
  assumes "culpable exampleAct"
    "\<not> grave exampleAct"
    "\<forall> a. mortal a \<longrightarrow> grave a"
  shows "\<exists> a. culpable a \<and> \<not> mortal a"
  using assms by blast

lemma the_restriction_in_the_gloss_to_injurious_lies_leaves_other_cases_outside_the_cited_proofs_scope:
  fixes injurious threatened :: "'a \<Rightarrow> bool"
    and harmful other :: "'a"
  assumes "\<forall> a. injurious a \<longrightarrow> threatened a"
    "injurious harmful"
    "\<not> injurious other"
  shows "threatened harmful \<and> \<not> (\<forall> a. injurious a)"
  using assms by blast

lemma the_decalogues_prohibition_of_false_witness_is_ordered_to_charity_as_are_its_other_precepts:
  fixes numbered :: "'c \<Rightarrow> bool"
    and isEndOf :: "'e \<Rightarrow> 'c \<Rightarrow> bool"
    and charity :: "'e"
    and falseWitness other :: "'c"
  assumes "numbered falseWitness \<and> numbered other"
    "\<forall> c. numbered c \<longrightarrow> isEndOf charity c"
  shows "isEndOf charity falseWitness \<and> isEndOf charity other"
  by (rule an_end_to_which_every_decalogue_precept_is_ordered_need_not_be_one_more_numbered_entry[where numbered=numbered]) (use assms in auto)+

lemma the_broad_sense_of_inequity_in_first_john_can_include_a_venial_fault:
  fixes sinful broadInequity grave :: "'a \<Rightarrow> bool"
    and venialAct :: "'a"
  assumes "sinful venialAct"
    "\<not> grave venialAct"
    "\<forall> a. sinful a \<longrightarrow> broadInequity a"
  shows "\<not> (\<forall> a. broadInequity a \<longrightarrow> grave a)"
  using assms by blast

lemma failure_of_a_later_deed_to_earn_a_reward_does_not_imply_forfeiture_of_a_reward_for_an_earlier_disposition:
  fixes earnsEternal cancelsEarlier :: "'a \<Rightarrow> bool"
    and priorAffection laterAct :: "'a"
  assumes "earnsEternal priorAffection"
    "\<not> earnsEternal laterAct"
    "\<not> cancelsEarlier laterAct"
  shows "earnsEternal priorAffection \<and> \<not> (\<forall> a. \<not> earnsEternal a \<longrightarrow> cancelsEarlier a)"
  using assms by blast

lemma personal_station_changes_the_moral_species_only_through_some_further_specifying_feature:
  fixes speakerPerfect specifiesFurther differentSpecies :: "'a \<Rightarrow> bool"
    and ordinary :: "'a"
  assumes "speakerPerfect ordinary"
    "\<not> specifiesFurther ordinary"
    "\<forall> a. differentSpecies a \<longrightarrow> specifiesFurther a"
  shows "speakerPerfect ordinary \<and> \<not> differentSpecies ordinary"
  using assms by blast

end
