theory Hatred_And_The_Description_Of_Its_Object_Disputed
  imports Scope_And_Witness_In_Correction_Disputed Charity_And_Hatred
begin

lemma dionysiuss_universal_lovableness_applies_to_the_divine_good_under_the_judgment_of_goodness:
  fixes goodnessItself :: "'o \<Rightarrow> bool"
    and lovesAsGood hatesAsGood :: "'p \<Rightarrow> 'o \<Rightarrow> bool"
    and god :: "'o"
  assumes "goodnessItself god"
    "\<forall> p x. goodnessItself x \<longrightarrow> lovesAsGood p x"
    "\<forall> p x. lovesAsGood p x \<longrightarrow> \<not> hatesAsGood p x"
  shows "\<forall> p. \<not> hatesAsGood p god"
  using assms by blast

lemma the_identification_of_god_with_truth_transfers_ezras_claim_when_truth_is_taken_as_the_object:
  fixes welcomes :: "'p \<Rightarrow> 'o \<Rightarrow> bool"
    and truth god :: "'o"
  assumes "\<forall> p. welcomes p truth"
    "god = truth"
  shows "\<forall> p. welcomes p god"
  using assms by simp

lemma dionysiuss_conversion_of_all_to_god_excludes_aversion_only_under_a_univocal_reading_of_the_two_relations:
  fixes naturallyTendsToGod mayHateInSomeRespect :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. naturallyTendsToGod p"
    "\<forall> p. naturallyTendsToGod p \<longrightarrow> \<not> mayHateInSomeRespect p"
  shows "\<forall> p. \<not> mayHateInSomeRespect p"
  using assms by blast

lemma the_psalm_and_john_supply_a_counterexample_to_the_unqualified_claim_that_no_one_hates_god:
  fixes describedAsHatingGod canHateGod :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "describedAsHatingGod person"
    "\<forall> p. describedAsHatingGod p \<longrightarrow> canHateGod p"
  shows "\<not> (\<forall> p. \<not> canHateGod p)"
  using assms by blast

lemma vision_of_goodness_in_itself_excludes_hatred_under_that_very_description:
  fixes seesEssence seesGoodnessAsGood hatesUnderThatDescription :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. seesEssence p \<longrightarrow> seesGoodnessAsGood p"
    "\<forall> p. seesGoodnessAsGood p \<longrightarrow> \<not> hatesUnderThatDescription p"
  shows "\<forall> p. seesEssence p \<longrightarrow> \<not> hatesUnderThatDescription p"
  using assms by blast

lemma natural_love_of_knowing_truth_distinguishes_the_effects_considered_in_the_argument_from_ezra:
  fixes naturallyLoved hatesGodAsSource :: "'p \<Rightarrow> 'e \<Rightarrow> bool"
    and knowledgeOfTruth :: "'e"
  assumes "\<forall> p. naturallyLoved p knowledgeOfTruth"
    "\<forall> p e. naturallyLoved p e \<longrightarrow> \<not> hatesGodAsSource p e"
  shows "\<forall> p. \<not> hatesGodAsSource p knowledgeOfTruth"
  using assms by blast

lemma the_tendency_toward_divine_likeness_in_being_belongs_to_each_existing_creature:
  fixes existsAsCreature derivesBeing tendsToLikeness :: "'x \<Rightarrow> bool"
  assumes "\<forall> x. existsAsCreature x \<longrightarrow> derivesBeing x"
    "\<forall> x. derivesBeing x \<longrightarrow> tendsToLikeness x"
  shows "\<forall> x. existsAsCreature x \<longrightarrow> tendsToLikeness x"
  using assms by blast

lemma the_objection_from_the_sins_against_the_spirit_needs_the_list_of_specific_names_to_exhaust_every_greatest_fault:
  fixes itemized greatest :: "'f \<Rightarrow> bool"
    and hatred :: "'f"
  assumes "\<not> itemized hatred"
    "\<forall> f. greatest f \<longrightarrow> itemized f"
  shows "\<not> greatest hatred"
  using assms by blast

lemma the_objection_measures_culpable_distance_from_god_by_the_distance_of_intellectual_knowledge:
  fixes furtherInKnowledge graverFault :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and unbeliever believer :: "'p"
  assumes "furtherInKnowledge unbeliever believer"
    "\<forall> p q. furtherInKnowledge p q \<longrightarrow> graverFault p q"
  shows "graverFault unbeliever believer"
  using assms by blast

lemma disliking_a_penalty_and_hating_its_author_receive_the_same_rank_only_on_a_further_assumption:
  fixes gravity :: "'a \<Rightarrow> 'r"
    and maximal :: "'r \<Rightarrow> bool"
    and penaltyAversion divineHatred :: "'a"
  assumes "gravity divineHatred = gravity penaltyAversion"
    "\<not> maximal (gravity penaltyAversion)"
  shows "\<not> maximal (gravity divineHatred)"
  using assms by simp

lemma a_maximum_of_goodness_gives_the_maximum_opposed_fault_under_the_aristotelian_polarity_principle:
  fixes best worst :: "'a \<Rightarrow> bool"
    and opposite :: "'a \<Rightarrow> 'a"
    and love hatred :: "'a"
  assumes "best love"
    "\<forall> a. best a \<longrightarrow> worst (opposite a)"
    "opposite love = hatred"
  shows "worst hatred"
  using assms by metis

lemma a_feature_common_to_all_special_offenses_can_underlie_each_without_being_an_additional_listed_species:
  fixes listedSpecies deliberateAversion sharesFeature :: "'f \<Rightarrow> bool"
    and one :: "'f"
  assumes "listedSpecies one"
    "\<forall> f. listedSpecies f \<longrightarrow> deliberateAversion f"
    "\<forall> f. deliberateAversion f \<longrightarrow> sharesFeature f"
  shows "\<forall> f. listedSpecies f \<longrightarrow> sharesFeature f \<and> sharesFeature one"
  using assms by blast

lemma bare_absence_of_faith_is_insufficient_for_the_voluntary_rejection_assumed_in_the_gravity_comparison:
  fixes heard lacksFaith resists :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "\<not> heard person"
    "lacksFaith person"
    "\<forall> p. resists p \<longrightarrow> heard p"
  shows "lacksFaith person \<and> \<not> resists person"
  using assms by (rule absence_before_preaching_does_not_imply_refusal)

lemma dislike_of_a_painful_penalty_can_coexist_with_reverence_for_divine_justice:
  fixes dislikesPain reveresJustice hatesJustice :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "dislikesPain person"
    "reveresJustice person"
    "\<forall> p. reveresJustice p \<longrightarrow> \<not> hatesJustice p"
  shows "\<exists> p. dislikesPain p \<and> \<not> hatesJustice p"
  using assms by blast

lemma the_objection_from_luke_requires_identifying_the_hatred_mentioned_with_hatred_of_the_relatives_nature:
  fixes prescribed sinful unqualifiedHatred :: "'a \<Rightarrow> bool"
    and response :: "'a"
  assumes "prescribed response"
    "unqualifiedHatred response"
    "\<forall> a. prescribed a \<longrightarrow> \<not> sinful a"
  shows "\<exists> a. unqualifiedHatred a \<and> \<not> sinful a"
  using assms by blast

lemma the_objection_from_romans_takes_the_object_of_divine_disapproval_to_be_the_person_without_qualification:
  fixes imitatesDivineJudgment unqualifiedHatred sinful :: "'a \<Rightarrow> bool"
    and response :: "'a"
  assumes "imitatesDivineJudgment response"
    "unqualifiedHatred response"
    "\<forall> a. imitatesDivineJudgment a \<longrightarrow> \<not> sinful a"
  shows "\<exists> a. unqualifiedHatred a \<and> \<not> sinful a"
  using assms by blast

lemma the_natural_recoil_argument_depends_on_taking_the_enemys_person_as_the_contrary_of_the_agents_good:
  fixes treatedAsContrary naturalAversion sinfulAversion :: "'p \<Rightarrow> bool"
    and enemy :: "'p"
  assumes "treatedAsContrary enemy"
    "\<forall> p. treatedAsContrary p \<longrightarrow> naturalAversion p"
    "\<forall> p. naturalAversion p \<longrightarrow> \<not> sinfulAversion p"
  shows "\<not> sinfulAversion enemy"
  using assms by blast

lemma first_johns_image_of_darkness_is_read_as_a_judgment_on_unqualified_hatred_of_a_brother:
  fixes hatesBrother inDarkness sins :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. hatesBrother p \<longrightarrow> inDarkness p"
    "\<forall> p. inDarkness p \<longrightarrow> sins p"
  shows "\<forall> p. hatesBrother p \<longrightarrow> sins p"
  using assms by blast

lemma honoring_a_parent_in_virtue_of_origin_can_coexist_with_opposing_an_obstacle_to_discipleship:
  fixes opposes :: "'r \<Rightarrow> bool"
    and obstacle kinship :: "'r"
  assumes "opposes obstacle"
    "\<not> opposes kinship"
  shows "obstacle \<noteq> kinship"
  using assms by (rule opposing_the_obstacle_in_a_relative_does_not_entail_rejecting_the_kinship_itself)

lemma opposition_to_a_detractors_fault_can_coexist_with_willing_the_persons_participation_in_good:
  fixes capable willsBeatitude :: "'p \<Rightarrow> bool"
    and impedes opposes :: "'f \<Rightarrow> 'p \<Rightarrow> bool"
    and person :: "'p"
    and fault :: "'f"
  assumes "capable person"
    "impedes fault person"
    "\<forall> p. capable p \<longrightarrow> willsBeatitude p"
    "\<forall> f p. impedes f p \<longrightarrow> willsBeatitude p \<longrightarrow> opposes f p"
  shows "willsBeatitude person \<and> opposes fault person"
  using assms by (rule opposing_a_neighbors_fault_can_be_consistent_with_loving_the_person)

lemma opposing_enmity_does_not_remove_the_enemys_shared_created_good:
  fixes createdGood owedLove :: "'p \<Rightarrow> bool"
    and hostility opposesFault :: "'f \<Rightarrow> 'p \<Rightarrow> bool"
    and enemy :: "'p"
    and enmity :: "'f"
  assumes "createdGood enemy"
    "hostility enmity enemy"
    "\<forall> p. createdGood p \<longrightarrow> owedLove p"
    "\<forall> f p. hostility f p \<longrightarrow> opposesFault f p"
  shows "owedLove enemy \<and> opposesFault enmity enemy"
  using assms by blast

end
