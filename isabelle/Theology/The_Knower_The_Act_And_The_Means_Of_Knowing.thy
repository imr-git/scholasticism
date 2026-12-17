theory The_Knower_The_Act_And_The_Means_Of_Knowing
  imports Human_Knowledge
begin

lemma the_exhaustion_of_objects_by_divine_knowledge_makes_human_knowledge_superfluous_only_on_a_novel_object_criterion:
  fixes knownByGod :: "'o \<Rightarrow> bool"
    and humanKnowledgeNeeded :: "bool"
  assumes "\<forall> x. knownByGod x"
    "humanKnowledgeNeeded \<longrightarrow> (\<exists> x. \<not> knownByGod x)"
  shows "\<not> humanKnowledgeNeeded"
  using assms by blast

lemma the_light_analogy_excludes_created_knowledge_if_every_lesser_light_competes_with_the_greater:
  fixes divine created :: "'l"
    and greater :: "'l \<Rightarrow> 'l \<Rightarrow> bool"
    and present shines :: "'l \<Rightarrow> bool"
  assumes "greater divine created"
    "present divine"
    "\<forall> x y. greater x y \<longrightarrow> present x \<longrightarrow> \<not> shines y"
  shows "\<not> shines created"
  using assms by blast

lemma the_light_received_by_the_air_is_a_counterexample_to_universal_obscuring_by_a_greater_light:
  fixes sun air :: "'l"
    and greater illuminates :: "'l \<Rightarrow> 'l \<Rightarrow> bool"
    and shines :: "'l \<Rightarrow> bool"
  assumes "greater sun air"
    "illuminates sun air"
    "\<forall> x y. illuminates x y \<longrightarrow> shines y"
  shows "shines air \<and> \<not> (\<forall> x y. greater x y \<longrightarrow> \<not> shines y)"
  using assms by blast

lemma unity_of_person_would_force_identity_of_the_acts_of_knowing_if_every_person_had_only_one_natural_act:
  fixes word :: "'p"
    and divine human :: "'a"
    and knowsBy :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "knowsBy word divine \<and> knowsBy word human"
    "\<forall> p a c. knowsBy p a \<longrightarrow> knowsBy p c \<longrightarrow> a = c"
  shows "divine = human"
  using assms by blast

lemma knowledge_predicated_of_one_person_can_have_two_natural_grounds_and_no_third_ground_in_union_itself:
  fixes divinity humanity :: "'n"
    and divineAct humanAct :: "'a"
    and ground :: "'a \<Rightarrow> 'n"
    and inPerson :: "'a \<Rightarrow> bool"
  assumes "inPerson divineAct \<and> inPerson humanAct"
    "ground divineAct = divinity \<and> ground humanAct = humanity"
    "divinity \<noteq> humanity"
  shows "(inPerson divineAct \<and> inPerson humanAct) \<and> divineAct \<noteq> humanAct"
  using assms by blast

lemma ambroses_assumed_human_understanding_supplies_an_act_of_created_knowledge_distinct_from_divine_knowing:
  fixes proper knows created divine :: "'a \<Rightarrow> bool"
    and assumedMind carnalPride :: "bool"
  assumes "assumedMind \<and> \<not> carnalPride"
    "assumedMind \<longrightarrow> (\<exists> a. proper a \<and> knows a)"
    "\<forall> a. proper a \<longrightarrow> created a"
    "\<forall> a. divine a \<longrightarrow> \<not> created a"
  shows "\<not> carnalPride \<and> (\<exists> a. knows a \<and> created a \<and> \<not> divine a)"
proof -
  have h: "\<exists>a. knows a \<and> created a \<and> \<not> divine a"
    by (rule a_perfected_human_intellect_has_an_act_of_its_own[where proper=proper]) (use assms in blast)+
  from h assms(1) show ?thesis by blast
qed

lemma the_objection_from_substantial_divinity_excludes_participated_light_only_if_the_same_mode_is_assigned_to_the_soul:
  fixes personalFullness sharedLight beatificSight :: "bool"
  assumes "personalFullness"
    "beatificSight \<longrightarrow> sharedLight"
    "personalFullness \<longrightarrow> \<not> sharedLight"
  shows "\<not> beatificSight"
  using assms by blast

lemma the_same_person_can_be_divine_in_essence_and_see_with_a_created_soul_by_participated_light:
  fixes divine humanSoul :: "'n"
    and uncreated receivesLight sees :: "'n \<Rightarrow> bool"
  assumes "uncreated divine"
    "\<not> uncreated humanSoul"
    "receivesLight humanSoul"
    "\<forall> n. receivesLight n \<longrightarrow> sees n"
  shows "(sees humanSoul \<and> receivesLight humanSoul) \<and> humanSoul \<noteq> divine"
  using assms by blast

lemma the_psalms_chosen_and_assumed_person_needs_no_further_created_beatitude_if_beatitude_has_only_one_respect:
  fixes assumed alreadyBlessed humanVisionRequired :: "bool"
  assumes "assumed"
    "assumed \<longrightarrow> alreadyBlessed"
    "alreadyBlessed \<longrightarrow> \<not> humanVisionRequired"
  shows "\<not> humanVisionRequired"
  using assms by blast

lemma the_uncreated_beatitude_predicated_by_personal_union_and_the_created_fulfillment_of_the_human_soul_are_distinguishable:
  fixes divineBeatitude humanFruition :: "'g"
    and uncreated fulfillsHuman belongs :: "'g \<Rightarrow> bool"
  assumes "uncreated divineBeatitude \<and> belongs divineBeatitude"
    "\<forall> g. fulfillsHuman g \<longrightarrow> \<not> uncreated g"
    "fulfillsHuman humanFruition \<and> belongs humanFruition"
  shows "(belongs divineBeatitude \<and> belongs humanFruition) \<and> divineBeatitude \<noteq> humanFruition"
  using assms by blast

lemma a_higher_supernatural_knowledge_excludes_beatific_knowledge_only_if_the_category_admits_no_coexisting_perfection:
  fixes divine beatific :: "'k"
    and supernatural present :: "'k \<Rightarrow> bool"
  assumes "supernatural divine \<and> supernatural beatific"
    "present divine"
    "divine \<noteq> beatific"
    "\<forall> x y. supernatural x \<longrightarrow> supernatural y \<longrightarrow> present x \<longrightarrow> present y \<longrightarrow> x = y"
  shows "\<not> present beatific"
  using assms by blast

lemma the_saying_i_know_him_yields_beatific_knowledge_on_its_reading_as_full_knowledge_by_the_human_soul:
  fixes christ :: "'p"
    and speaks knowsAsMan fullyKnows beatific :: "'p \<Rightarrow> bool"
  assumes "speaks christ"
    "\<forall> p. speaks p \<longrightarrow> knowsAsMan p"
    "fullyKnows christ"
    "\<forall> p. knowsAsMan p \<longrightarrow> fullyKnows p \<longrightarrow> beatific p"
  shows "knowsAsMan christ \<and> beatific christ"
  using assms by blast

lemma the_exclusion_of_faith_by_sight_does_not_generalize_to_infused_learning_without_a_common_incompatibility:
  fixes otherKnowledge beatific excludesFaceToFace :: "bool"
  assumes "beatific"
    "otherKnowledge \<longrightarrow> excludesFaceToFace"
    "excludesFaceToFace \<longrightarrow> \<not> beatific"
  shows "\<not> otherKnowledge"
  using assms by blast

lemma treating_infused_cognition_solely_as_a_journey_to_vision_would_make_it_unnecessary_once_vision_is_attained:
  fixes infused :: "'k"
    and onlyAPath stillNeeded :: "'k \<Rightarrow> bool"
    and arrived :: "bool"
  assumes "onlyAPath infused"
    "arrived"
    "\<forall> k. onlyAPath k \<longrightarrow> arrived \<longrightarrow> \<not> stillNeeded k"
  shows "\<not> stillNeeded infused"
  using assms by blast

lemma a_sign_first_used_to_reach_a_cause_can_still_be_known_more_fully_from_that_cause:
  fixes sign :: "'s"
    and cause :: "'c"
    and pointsTo explains :: "'s \<Rightarrow> 'c \<Rightarrow> bool"
    and known :: "'c \<Rightarrow> bool"
    and understood :: "'s \<Rightarrow> bool"
  assumes "pointsTo sign cause"
    "known cause"
    "explains sign cause"
    "\<forall> s c. known c \<longrightarrow> explains s c \<longrightarrow> understood s"
  shows "(pointsTo sign cause \<and> understood sign) \<and> \<not> (\<forall> s c. known c \<longrightarrow> pointsTo s c \<longrightarrow> \<not> understood s)"
  using assms by blast

lemma the_matter_analogy_excludes_two_knowings_only_if_both_are_received_as_rival_forms_in_the_same_respect:
  fixes beatific infused :: "'f"
    and sameSlot present :: "'f \<Rightarrow> bool"
  assumes "beatific \<noteq> infused"
    "sameSlot beatific \<and> sameSlot infused"
    "\<forall> f g. sameSlot f \<longrightarrow> sameSlot g \<longrightarrow> present f \<longrightarrow> present g \<longrightarrow> f = g"
    "present beatific"
  shows "\<not> present infused"
  using assms by blast

lemma the_divine_essence_immediately_seen_and_a_created_intelligible_species_do_not_compete_as_two_similar_images:
  fixes essence image :: "'f"
    and present representsAsSpecies :: "'f \<Rightarrow> bool"
  assumes "present essence \<and> \<not> representsAsSpecies essence"
    "present image \<and> representsAsSpecies image"
  shows "(present essence \<and> present image) \<and> essence \<noteq> image \<and> \<not> (\<forall> f. present f \<longrightarrow> \<not> representsAsSpecies f)"
  using assms by blast

lemma colossians_all_treasures_supports_infused_knowledge_if_it_counts_among_the_treasures_fitting_to_the_assumed_mind:
  fixes infused :: "'k"
    and treasure present :: "'k \<Rightarrow> bool"
  assumes "\<forall> k. treasure k \<longrightarrow> present k"
    "treasure infused"
  shows "\<exists> k. k = infused \<and> present k"
  using assms by blast

lemma the_absence_of_schooling_in_john_excludes_acquired_knowledge_only_if_schooling_is_indispensable_to_its_most_perfect_mode:
  fixes hasAcquired excellent schooled :: "bool"
  assumes "hasAcquired \<longrightarrow> excellent"
    "excellent \<longrightarrow> schooled"
    "\<not> schooled"
  shows "\<not> hasAcquired"
  using assms by blast

lemma infused_fullness_would_exclude_every_acquired_form_if_it_exhausted_each_receptive_order_of_the_intellect:
  fixes acquired addedWithinInfusedOrder :: "'f \<Rightarrow> bool"
  assumes "\<forall> f. \<not> addedWithinInfusedOrder f"
    "\<forall> f. acquired f \<longrightarrow> addedWithinInfusedOrder f"
  shows "\<not> (\<exists> f. acquired f)"
  using assms by blast

lemma fullness_relative_to_what_is_received_from_above_can_coexist_with_an_operation_on_a_phantasm:
  fixes phantasm :: "'f"
    and abstracts known :: "'f \<Rightarrow> bool"
    and infusedFullness :: "bool"
  assumes "infusedFullness"
    "abstracts phantasm"
    "\<forall> f. abstracts f \<longrightarrow> known f"
  shows "infusedFullness \<and> (\<exists> f. abstracts f \<and> known f)"
  using assms by blast

lemma the_nonduplication_of_acquired_habits_requires_the_prior_and_proposed_habits_to_have_the_same_formal_account:
  fixes infused acquired :: "'h"
    and kind :: "'h \<Rightarrow> 'k"
    and present :: "'h \<Rightarrow> bool"
  assumes "present infused"
    "infused \<noteq> acquired"
    "kind infused = kind acquired"
    "\<forall> x y. present x \<longrightarrow> present y \<longrightarrow> kind x = kind y \<longrightarrow> x = y"
  shows "\<not> present acquired"
  using assms by blast

lemma contrasting_the_origins_of_infused_and_acquired_habits_blocks_the_same_species_objection:
  fixes infused acquired :: "'h"
    and proportionedToImages :: "'h \<Rightarrow> bool"
  assumes "\<not> proportionedToImages infused"
    "proportionedToImages acquired"
  shows "infused \<noteq> acquired"
  using assms by blast

lemma learning_obedience_through_suffering_in_hebrews_supplies_an_instance_of_experiential_learning_on_the_glosss_reading:
  fixes suffering :: "'e"
    and experienced knowsThroughExperience :: "'e \<Rightarrow> bool"
    and acquiredMode :: "bool"
  assumes "experienced suffering"
    "\<forall> e. experienced e \<longrightarrow> knowsThroughExperience e"
    "(\<exists> e. knowsThroughExperience e) \<longrightarrow> acquiredMode"
  shows "knowsThroughExperience suffering \<and> acquiredMode"
  using assms by blast

end
