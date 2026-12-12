theory Aquinas_WhatItMeansForAnAngelToSense
  imports Aquinas_LearningFromImagesAndIlluminatingAnotherMind Lombard_Angelic_Grace_And_Power_Arguments
begin

lemma augustines_ascription_of_sensing_to_angelic_life_requires_a_literal_organic_reading_to_yield_a_sense_faculty:
  fixes angel :: "'kind"
    and senses understands needsNutrition hasSensitivePower :: "'kind \<Rightarrow> bool"
  assumes "senses angel \<and> understands angel \<and> \<not> needsNutrition angel"
    "\<forall> x. senses x \<longrightarrow> hasSensitivePower x"
  shows "(hasSensitivePower angel \<and> understands angel) \<and> \<not> (\<forall> x. senses x \<longrightarrow> needsNutrition x)"
  using assms by blast

lemma to_infer_a_sensory_memory_from_knowledge_by_experience_one_must_apply_the_human_history_of_experience_to_the_spirit:
  fixes fallen :: "'person"
    and event :: "'kind"
    and experienced knows :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and goodWill sensoryMemory :: "'person \<Rightarrow> bool"
  assumes "experienced fallen event"
    "\<forall> s f. experienced s f \<longrightarrow> knows s f"
    "\<not> goodWill fallen"
    "\<forall> s f. experienced s f \<longrightarrow> sensoryMemory s"
  shows "(knows fallen event \<and> sensoryMemory fallen) \<and> \<not> (\<forall> s. knows s event \<longrightarrow> goodWill s)"
  using empirical_knowledge_can_survive_the_loss_of_a_good_will[where fallen=fallen and event=event and experienced=experienced and knows=knows and goodWill=goodWill] assms by blast

lemma transferring_demonic_fancy_to_a_good_angel_requires_both_a_literal_reading_of_fancy_and_a_natural_faculty:
  fixes demon angel :: "'kind"
    and hasFancy hasImagination :: "'kind \<Rightarrow> bool"
    and nature :: "'kind \<Rightarrow> nat"
  assumes "hasFancy demon"
    "\<forall> x. hasFancy x \<longrightarrow> hasImagination x"
    "\<forall> x y. nature x = nature y \<longrightarrow> hasImagination x \<longrightarrow> hasImagination y"
    "nature demon = nature angel"
    "\<not> hasFancy angel"
  shows "(hasImagination demon \<and> hasImagination angel) \<and> \<not> (\<forall> x. hasImagination x \<longrightarrow> hasFancy x)"
  using assms by blast

lemma gregorys_comparison_in_mark_allows_the_angel_to_be_included_among_those_said_to_sense:
  fixes human beast angel :: "'kind"
    and senses discerns :: "'kind \<Rightarrow> bool"
  assumes "senses human \<and> senses beast \<and> discerns human \<and> discerns angel"
    "senses angel \<and> \<not> discerns beast"
  shows "(senses angel \<and> discerns angel) \<and> \<not> (\<forall> x. discerns x \<longrightarrow> \<not> senses x) \<and> beast \<noteq> angel"
  using assms by metis

lemma sharing_some_attribute_with_each_kind_of_creature_does_not_require_human_identity_with_each_kind:
  fixes human stone :: "'person"
    and considered :: "'person \<Rightarrow> bool"
    and aspect :: "'person \<Rightarrow> 'kind"
    and has :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "considered stone"
    "human \<noteq> stone"
    "\<forall> x. considered x \<longrightarrow> has human (aspect x) \<and> has x (aspect x)"
  shows "(\<forall> x. considered x \<longrightarrow> (\<exists> f. has human f \<and> has x f)) \<and> \<not> (\<forall> x. considered x \<longrightarrow> human = x)"
  using assms by blast

lemma the_absence_of_a_naturally_united_body_rules_out_sight_and_hearing_whose_organs_would_belong_to_that_body:
  fixes angel :: "'person"
    and eyeSight hearing :: "'kind"
    and intellectual incorporealWhole naturalBody :: "'person \<Rightarrow> bool"
    and sensory :: "'kind \<Rightarrow> bool"
    and belongsTo organIn :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "intellectual angel"
    "\<forall> x. intellectual x \<longrightarrow> incorporealWhole x"
    "\<forall> x. naturalBody x \<longrightarrow> \<not> incorporealWhole x"
    "\<forall> f x. organIn f x \<longrightarrow> naturalBody x"
    "\<forall> f x. sensory f \<longrightarrow> belongsTo f x \<longrightarrow> organIn f x"
    "sensory eyeSight \<and> sensory hearing"
  shows "(\<not> belongsTo eyeSight angel \<and> \<not> belongsTo hearing angel) \<and> (\<forall> f. sensory f \<longrightarrow> \<not> belongsTo f angel)"
  using dionysiuss_predication_of_incorporeality_supports_the_denial_of_a_natural_body_when_it_applies_to_the_whole_angel[where angel=angel and intellectual=intellectual and incorporealWhole=incorporealWhole and naturalBody=naturalBody] no_angelic_sensory_power_operating_through_an_organ[where angel=angel and sensory=sensory and belongsTo=belongsTo and organIn=organIn] assms by blast

lemma the_exclusion_of_all_organ_bound_powers_leaves_intellect_and_will_under_the_stated_classification_of_faculties:
  fixes intellect will :: "'kind"
    and belongs organic cognitive :: "'kind \<Rightarrow> bool"
  assumes "\<forall> f. belongs f \<longrightarrow> f = intellect \<or> f = will \<or> organic f"
    "\<forall> f. belongs f \<longrightarrow> \<not> organic f"
    "cognitive intellect"
    "\<not> cognitive will"
  shows "(\<forall> f. belongs f \<longrightarrow> f = intellect \<or> f = will) \<and> (\<forall> f. belongs f \<longrightarrow> cognitive f \<longrightarrow> f = intellect) \<and> intellect \<noteq> will"
  using assms by metis

lemma augustines_two_accounts_of_spiritual_punishment_retain_the_same_claim_about_pain_under_opposite_bodily_hypotheses:
  fixes aerialCase incorporealCase :: "'kind"
    and hasAirBody contactPain bodilyPain pained :: "'kind \<Rightarrow> bool"
  assumes "hasAirBody aerialCase \<and> bodilyPain aerialCase"
    "\<not> hasAirBody incorporealCase \<and> contactPain incorporealCase"
    "\<forall> w. bodilyPain w \<longrightarrow> pained w"
    "\<forall> w. contactPain w \<longrightarrow> pained w"
  shows "(pained aerialCase \<and> pained incorporealCase) \<and> \<not> (\<forall> w. pained w \<longrightarrow> hasAirBody w)"
  using assms by blast

lemma a_shared_certainty_of_apprehension_can_explain_the_name_sense_without_a_shared_organ:
  fixes senseCase judgmentCase :: "'kind"
    and certain calledSense organic :: "'kind \<Rightarrow> bool"
  assumes "certain senseCase \<and> organic senseCase \<and> certain judgmentCase \<and> \<not> organic judgmentCase"
    "\<forall> a. certain a \<longrightarrow> calledSense a"
  shows "(calledSense senseCase \<and> calledSense judgmentCase) \<and> \<not> (\<forall> a. calledSense a \<longrightarrow> organic a)"
  using assms by blast

lemma an_intellectual_knowledge_of_an_individuating_feature_supplies_a_shared_object_for_experience_without_a_shared_sense_power:
  fixes thing :: "'person"
    and individual knownSingularly bySense :: "'person \<Rightarrow> bool"
    and formOf :: "'person \<Rightarrow> 'kind"
    and presentsMatter presentsForm :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "individual thing"
    "\<forall> x. individual x \<longrightarrow> presentsMatter (formOf x) x \<and> presentsForm (formOf x) x"
    "\<forall> f x. presentsMatter f x \<longrightarrow> presentsForm f x \<longrightarrow> knownSingularly x"
    "\<not> bySense thing"
  shows "(knownSingularly thing \<and> \<not> bySense thing) \<and> \<not> (\<forall> x. knownSingularly x \<longrightarrow> bySense x)"
  using impressed_species_disclose_individuating_features[where individual=individual and formOf=formOf and presentsMatter=presentsMatter and presentsForm=presentsForm and knownSingularly=knownSingularly] assms by blast

lemma retaining_an_intelligible_content_can_count_as_memory_when_the_sensory_faculty_is_absent:
  fixes angel :: "'kind"
    and retains attends hasSensoryMemory calledMemory :: "'kind \<Rightarrow> bool"
  assumes "retains angel \<and> \<not> attends angel"
    "\<not> hasSensoryMemory angel"
    "\<forall> x. retains x \<longrightarrow> calledMemory x"
  shows "(calledMemory angel \<and> \<not> attends angel) \<and> \<not> (\<forall> x. calledMemory x \<longrightarrow> hasSensoryMemory x)"
  using assms by blast

lemma a_practical_error_about_the_good_and_mistaking_a_dream_image_for_its_object_can_share_error_through_different_faculties:
  fixes dream practical :: "'kind"
    and imageTakenAsThing falseGood mistaken throughImagination :: "'kind \<Rightarrow> bool"
  assumes "imageTakenAsThing dream \<and> throughImagination dream"
    "falseGood practical \<and> \<not> throughImagination practical"
    "\<forall> x. imageTakenAsThing x \<longrightarrow> mistaken x"
    "\<forall> x. falseGood x \<longrightarrow> mistaken x"
  shows "(mistaken dream \<and> mistaken practical) \<and> \<not> (\<forall> x. mistaken x \<longrightarrow> throughImagination x)"
  using assms by blast

end
