theory Assent_And_Inquiry_Disputed
  imports Faith_Interior_Act
begin

lemma if_all_thought_meant_demonstrative_inquiry_faith_would_exclude_thought:
  fixes considers inquires faith :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. considers a \<longrightarrow> inquires a"
    "\<forall> a. faith a \<longrightarrow> \<not> inquires a"
  shows "\<forall> a. faith a \<longrightarrow> \<not> considers a"
  using assms by blast

lemma restricting_thought_to_the_sensitive_power_excludes_the_intellectual_act:
  fixes cogitation sensitive faith :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. cogitation a \<longrightarrow> sensitive a"
    "\<forall> a. faith a \<longrightarrow> \<not> sensitive a"
  shows "\<forall> a. faith a \<longrightarrow> \<not> cogitation a"
  using assms by blast

lemma classing_all_assent_as_volitional_would_exclude_assent_from_belief:
  fixes assent strictlyVolitional belief :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. assent a \<longrightarrow> strictlyVolitional a"
    "\<forall> a. belief a \<longrightarrow> \<not> strictlyVolitional a"
  shows "\<forall> a. belief a \<longrightarrow> \<not> assent a"
  using assms by blast

lemma augustines_definition_assigns_both_thought_and_assent_to_believing:
  fixes believes considers assents :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "\<forall> a. believes a \<longleftrightarrow> considers a \<and> assents a"
    "believes act"
  shows "considers act \<and> assents act"
  using assms by blast

lemma inquiry_into_credentials_need_not_demonstrate_the_believed_object:
  fixes considersTestimony demonstratesContent inquiries :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "considersTestimony act"
    "\<forall> a. considersTestimony a \<longrightarrow> inquiries a"
    "\<not> demonstratesContent act"
  shows "\<exists> a. inquiries a \<and> \<not> demonstratesContent a"
  using assms by blast

lemma intellectual_consideration_supplies_a_sense_of_thought_beyond_the_cogitative_power:
  fixes intellectuallyConsiders calledThinking sensitiveCogitation :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "intellectuallyConsiders act"
    "\<forall> a. intellectuallyConsiders a \<longrightarrow> calledThinking a"
    "\<not> sensitiveCogitation act"
  shows "\<not> (\<forall> a. calledThinking a \<longrightarrow> sensitiveCogitation a)"
  using assms by blast

lemma a_voluntary_determination_can_move_an_intellectual_act_of_assent:
  fixes elicitedBy movedBy :: "'a \<Rightarrow> 'p \<Rightarrow> bool"
    and act :: "'a"
    and intellect will :: "'p"
  assumes "elicitedBy act intellect"
    "movedBy act will"
    "intellect \<noteq> will"
  shows "\<exists> a. \<exists> p q. p \<noteq> q \<and> elicitedBy a p \<and> movedBy a q"
  using assms by blast

lemma if_one_habit_has_one_kind_of_act_then_distinct_acts_cannot_both_be_its_unique_kind:
  fixes actKindOfFaith :: "'k \<Rightarrow> bool"
    and first second :: "'k"
  assumes "actKindOfFaith first"
    "actKindOfFaith second"
    "\<forall> a b. actKindOfFaith a \<longrightarrow> actKindOfFaith b \<longrightarrow> a = b"
  shows "first = second"
  using assms by blast

lemma a_ground_shared_by_every_act_cannot_distinguish_one_subclass_from_another:
  fixes faithful groundedInFirstTruth :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. faithful a \<longrightarrow> groundedInFirstTruth a"
  shows "\<not> (\<exists> a. faithful a \<and> \<not> groundedInFirstTruth a)"
  using assms by blast

lemma assent_to_existence_taken_barely_need_not_identify_a_faithful_person:
  fixes affirmsExistence faithful :: "'p \<Rightarrow> bool"
    and outsider :: "'p"
  assumes "affirmsExistence outsider"
    "\<not> faithful outsider"
  shows "\<not> (\<forall> p. affirmsExistence p \<longrightarrow> faithful p)"
  using assms by blast

lemma assigning_all_motion_to_an_end_exclusively_to_the_will_would_exclude_intellectual_acts:
  fixes movesToEnd elicitedOnlyByWill believing :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. movesToEnd a \<longrightarrow> elicitedOnlyByWill a"
    "\<forall> a. believing a \<longrightarrow> \<not> elicitedOnlyByWill a"
  shows "\<forall> a. believing a \<longrightarrow> \<not> movesToEnd a"
  using assms by blast

lemma augustines_three_formulas_can_be_related_to_one_object_of_faith:
  fixes augustinian acceptedForAnalysis :: "'f \<Rightarrow> bool"
    and material formal finalEnd :: "'f"
  assumes "\<forall> f. augustinian f \<longrightarrow> acceptedForAnalysis f"
    "augustinian material \<and> augustinian formal \<and> augustinian finalEnd"
  shows "acceptedForAnalysis material \<and> acceptedForAnalysis formal \<and> acceptedForAnalysis finalEnd"
  using assms by blast

lemma several_object_relations_can_be_predicated_of_one_believing_act:
  fixes hasTopic hasGround hasEnd :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "hasTopic act"
    "hasGround act"
    "hasEnd act"
  shows "\<exists> a. hasTopic a \<and> hasGround a \<and> hasEnd a"
  using assms by blast

lemma a_common_ground_and_a_further_relation_can_apply_to_the_same_act:
  fixes believes grounded concernsGod :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "\<forall> a. believes a \<longrightarrow> grounded a"
    "believes act"
    "concernsGod act"
  shows "\<exists> a. grounded a \<and> concernsGod a"
  using assms by blast

lemma affirming_existence_is_insufficient_for_assent_to_the_object_as_faith_determines_it:
  fixes affirmsExistence graspsConditions affirmsAsFaith :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "affirmsExistence person"
    "\<not> graspsConditions person"
    "\<forall> p. affirmsAsFaith p \<longrightarrow> graspsConditions p"
  shows "\<exists> p. affirmsExistence p \<and> \<not> affirmsAsFaith p"
  using assms by blast

lemma the_will_can_direct_an_act_of_intellect_to_its_final_object:
  fixes actOfIntellect :: "'a \<Rightarrow> bool"
    and directedByWill reachesToward :: "'a \<Rightarrow> 'e \<Rightarrow> bool"
    and belief :: "'a"
    and god :: "'e"
  assumes "actOfIntellect belief"
    "directedByWill belief god"
    "\<forall> a e. directedByWill a e \<longrightarrow> reachesToward a e"
  shows "\<exists> a. actOfIntellect a \<and> reachesToward a god"
  using assms by blast

lemma self_sufficiency_of_natural_endowments_would_exclude_a_required_supernatural_belief:
  fixes requiredForEnd natural :: "'m \<Rightarrow> bool"
    and faith :: "'m"
  assumes "\<forall> m. requiredForEnd m \<longrightarrow> natural m"
    "\<not> natural faith"
  shows "\<not> requiredForEnd faith"
  using assms by blast

lemma a_demonstrative_test_for_safe_assent_would_exclude_what_cannot_be_resolved_to_first_principles:
  fixes safeAssent resolvesToFirstPrinciples :: "'p \<Rightarrow> bool"
    and article :: "'p"
  assumes "\<forall> p. safeAssent p \<longrightarrow> resolvesToFirstPrinciples p"
    "\<not> resolvesToFirstPrinciples article"
  shows "\<not> safeAssent article"
  using assms by blast

lemma extending_natural_vision_to_every_required_truth_would_remove_the_need_for_unseen_belief:
  fixes requiredForSalvation seenFromCreatures receivedAsUnseen :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. requiredForSalvation p \<longrightarrow> seenFromCreatures p"
    "\<forall> p. seenFromCreatures p \<longrightarrow> \<not> receivedAsUnseen p"
  shows "\<forall> p. requiredForSalvation p \<longrightarrow> \<not> receivedAsUnseen p"
  using assms by blast

lemma hebrews_makes_faith_a_necessary_condition_for_pleasing_god:
  fixes saved pleasing hasFaith :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. saved p \<longrightarrow> pleasing p"
    "\<forall> p. pleasing p \<longrightarrow> hasFaith p"
  shows "\<forall> p. saved p \<longrightarrow> hasFaith p"
  using assms by blast

lemma a_perfection_depending_on_higher_knowledge_exceeds_natural_self_sufficiency:
  fixes neededForEnd naturallyAvailable :: "'k \<Rightarrow> bool"
    and higherKnowledge :: "'k"
  assumes "neededForEnd higherKnowledge"
    "\<not> naturallyAvailable higherKnowledge"
  shows "\<not> (\<forall> k. neededForEnd k \<longrightarrow> naturallyAvailable k)"
  using assms by blast

lemma infused_faith_supplies_a_ground_for_discrimination_other_than_a_natural_demonstration:
  fixes discriminatesByFaith hasDemonstration canJudge :: "'p \<Rightarrow> bool"
    and claim :: "'p"
  assumes "discriminatesByFaith claim"
    "\<not> hasDemonstration claim"
    "\<forall> p. discriminatesByFaith p \<longrightarrow> canJudge p"
  shows "\<exists> p. canJudge p \<and> \<not> hasDemonstration p"
  using assms by blast

lemma some_truth_accessible_to_faith_surpasses_what_reason_reaches_from_creatures:
  fixes throughReason throughFaith :: "'p \<Rightarrow> bool"
    and common further :: "'p"
  assumes "throughReason common \<and> throughFaith common"
    "throughFaith further"
    "\<not> throughReason further"
  shows "(\<exists> p. throughReason p \<and> throughFaith p) \<and> \<not> (\<forall> p. throughFaith p \<longrightarrow> throughReason p)"
  using assms by blast

lemma an_already_sufficient_means_would_make_a_second_means_superfluous_on_the_objections_assumption:
  fixes naturallyProvable alternativeSuperfluous mustBeProposedForFaith :: "'p \<Rightarrow> bool"
    and claim :: "'p"
  assumes "naturallyProvable claim"
    "\<forall> p. naturallyProvable p \<longrightarrow> alternativeSuperfluous p"
    "\<forall> p. mustBeProposedForFaith p \<longrightarrow> \<not> alternativeSuperfluous p"
  shows "\<not> mustBeProposedForFaith claim"
  using assms by blast

lemma treating_provability_as_actual_knowledge_in_every_hearer_would_exclude_belief:
  fixes provable known believed :: "'p \<Rightarrow> bool"
    and claim :: "'p"
  assumes "provable claim"
    "\<forall> p. provable p \<longrightarrow> known p"
    "\<forall> p. known p \<longrightarrow> \<not> believed p"
  shows "\<not> believed claim"
  using assms by blast

lemma a_uniform_obligation_for_all_knowable_truths_is_incompatible_with_a_single_exception:
  fixes knowable obligatory :: "'p \<Rightarrow> bool"
    and proposed exceptionCase :: "'p"
  assumes "knowable proposed"
    "knowable exceptionCase"
    "\<forall> p q. knowable p \<longrightarrow> knowable q \<longrightarrow> obligatory p \<longrightarrow> obligatory q"
    "\<not> obligatory exceptionCase"
  shows "\<not> obligatory proposed"
  using assms by blast

lemma divine_unity_supplies_a_claim_both_demonstrable_and_proposed_for_faith:
  fixes demonstrable proposedForFaith :: "'p \<Rightarrow> bool"
    and unity :: "'p"
  assumes "demonstrable unity"
    "proposedForFaith unity"
  shows "\<not> (\<forall> p. demonstrable p \<longrightarrow> \<not> proposedForFaith p)"
  using assms by blast

lemma an_unequal_distribution_of_demonstration_leaves_a_role_for_testimony:
  fixes canDemonstrate reachedByTestimony :: "'p \<Rightarrow> bool"
    and philosopher learner :: "'p"
  assumes "canDemonstrate philosopher"
    "\<not> canDemonstrate learner"
    "reachedByTestimony learner"
  shows "(\<exists> p. canDemonstrate p) \<and> (\<exists> p. reachedByTestimony p \<and> \<not> canDemonstrate p)"
  using assms by blast

lemma different_knowers_can_stand_to_one_claim_by_demonstration_and_by_faith:
  fixes knows believes :: "'p \<Rightarrow> 'c \<Rightarrow> bool"
    and teacher learner :: "'p"
    and claim :: "'c"
  assumes "knows teacher claim"
    "believes learner claim"
    "\<forall> p c. knows p c \<longrightarrow> \<not> believes p c"
  shows "teacher \<noteq> learner"
  using assms by blast

lemma knowable_truths_can_differ_in_their_order_to_beatitude:
  fixes knowable ordersToBeatitude :: "'p \<Rightarrow> bool"
    and first second :: "'p"
  assumes "knowable first \<and> knowable second"
    "ordersToBeatitude first \<and> \<not> ordersToBeatitude second"
  shows "\<not> (\<forall> p q. knowable p \<longrightarrow> knowable q \<longrightarrow> (ordersToBeatitude p \<longleftrightarrow> ordersToBeatitude q))"
  using assms by blast

end
