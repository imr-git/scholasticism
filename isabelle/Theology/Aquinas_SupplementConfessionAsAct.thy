theory Aquinas_SupplementConfessionAsAct
  imports Aquinas_SupplementConfessionConditions
begin

lemma a_public_fault_would_refute_a_definition_requiring_unqualified_secrecy:
  fixes publicFault :: "'e"
    and confessible publiclyManifest :: "'e \<Rightarrow> bool"
  assumes "confessible publicFault"
      "publiclyManifest publicFault"
  shows "\<not> ((\<forall> x. confessible x \<longrightarrow> \<not> publiclyManifest x))"
  using assms by blast

lemma an_earliest_cause_would_displace_hope_only_if_a_definition_must_name_that_earliest_cause:
  fixes fear hope :: "'e"
    and earlierThan :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and mayNameAsMotive :: "'e \<Rightarrow> bool"
  assumes "earlierThan fear hope"
      "(\<forall> x y. earlierThan x y \<longrightarrow> \<not> mayNameAsMotive y)"
  shows "\<not> mayNameAsMotive hope"
  using assms by blast

lemma a_seal_would_preclude_disclosure_only_if_the_same_audience_were_meant:
  fixes fault :: "'e"
    and underSeal disclosedToAny :: "'e \<Rightarrow> bool"
  assumes "underSeal fault"
      "(\<forall> x. underSeal x \<longrightarrow> \<not> disclosedToAny x)"
  shows "\<not> disclosedToAny fault"
  using assms by blast

lemma an_omission_would_make_a_definition_inadequate_only_under_an_exhaustiveness_requirement:
  fixes keys :: "'e"
    and relevantFeature namedInFirstDefinition :: "'e \<Rightarrow> bool"
    and adequate :: "bool"
  assumes "relevantFeature keys"
      "\<not> namedInFirstDefinition keys"
      "adequate \<longrightarrow> (\<forall> x. relevantFeature x \<longrightarrow> namedInFirstDefinition x)"
  shows "\<not> adequate"
  using assms by blast

lemma knowledge_as_a_private_person_can_coexist_with_absence_of_knowledge_as_judge:
  fixes priest :: "'e"
    and fault :: "'f"
    and knowsPrivately knowsJudicially :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "knowsPrivately priest fault"
      "\<not> knowsJudicially priest fault"
  shows "\<not> ((\<forall> x y. knowsPrivately x y \<longrightarrow> knowsJudicially x y))"
  using assms by blast

lemma the_primary_motive_at_confession_need_not_be_the_earliest_movement_of_penance:
  fixes fear charity hopeAtConfession :: "nat"
  assumes "fear < charity"
      "charity \<le> hopeAtConfession"
  shows "fear < hopeAtConfession"
  using assms by auto

lemma disclosure_to_the_priest_and_concealment_from_others_are_consistent:
  fixes priest other :: "'e"
    and fault :: "'f"
    and disclosedTo :: "'f \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "disclosedTo fault priest"
      "\<not> disclosedTo fault other"
  shows "priest \<noteq> other \<and> ((\<exists> x. disclosedTo fault x))"
  using assms by metis

lemma two_descriptions_can_attend_to_different_causes_of_one_act:
  fixes first second :: "'e"
    and act :: "'f"
    and describes :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and mentionsKeys :: "'e \<Rightarrow> bool"
  assumes "describes first act"
      "describes second act"
      "\<not> mentionsKeys first"
      "mentionsKeys second"
  shows "(\<exists> x y. describes x act \<and> describes y act \<and> x \<noteq> y)"
  using assms by metis

lemma restricting_every_virtuous_act_to_natural_law_would_exclude_the_instituted_rite:
  fixes rite :: "'e"
    and naturalPrescription virtuousAct :: "'e \<Rightarrow> bool"
  assumes "\<not> naturalPrescription rite"
      "(\<forall> x. virtuousAct x \<longrightarrow> naturalPrescription x)"
  shows "\<not> virtuousAct rite"
  using assms by blast

lemma requiring_every_virtuous_act_to_be_available_to_the_innocent_would_exclude_an_act_about_past_fault:
  fixes confessesFault :: "'e"
    and availableToInnocent virtuousAct :: "'e \<Rightarrow> bool"
  assumes "\<not> availableToInnocent confessesFault"
      "(\<forall> x. virtuousAct x \<longrightarrow> availableToInnocent x)"
  shows "\<not> virtuousAct confessesFault"
  using assms by blast

lemma distinct_graces_would_imply_exclusive_classes_of_acts_only_with_a_disjointness_premise:
  fixes confession :: "'e"
    and sacramental virtuous :: "'e \<Rightarrow> bool"
  assumes "sacramental confession"
      "(\<forall> x. sacramental x \<longrightarrow> \<not> virtuous x)"
  shows "\<not> virtuous confession"
  using assms by blast

lemma the_transcribed_negative_conflicts_with_the_affirmative_conclusion_of_the_leonine_edition:
  fixes confession :: "'e"
    and commanded virtuous :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. commanded x \<longrightarrow> virtuous x)"
      "commanded confession"
  shows "virtuous confession \<and> \<not> (\<not> virtuous confession)"
  using assms by blast

lemma meritorious_confession_meets_the_criterion_for_an_act_of_virtue_in_the_second_contrary_argument:
  fixes confession :: "'e"
    and opensHeaven meritorious virtuous :: "'e \<Rightarrow> bool"
  assumes "opensHeaven confession"
      "(\<forall> x. opensHeaven x \<longrightarrow> meritorious x)"
      "(\<forall> x. meritorious x \<longrightarrow> virtuous x)"
  shows "virtuous confession"
  using assms by blast

lemma natural_inclination_to_truth_and_divine_specification_of_circumstances_have_distinct_objects:
  fixes generalTruth specifiedForm :: "'e"
    and naturallyInclined divinelyDetermined :: "'e \<Rightarrow> bool"
  assumes "naturallyInclined generalTruth"
      "divinelyDetermined specifiedForm"
      "generalTruth \<noteq> specifiedForm"
  shows "(\<exists> x y. naturallyInclined x \<and> divinelyDetermined y \<and> x \<noteq> y)"
  using assms by blast

lemma a_habit_can_be_present_while_the_object_of_its_particular_act_is_absent:
  fixes innocent :: "'e"
    and hasHabit previouslySinned makesPenitentialConfession :: "'e \<Rightarrow> bool"
  assumes "hasHabit innocent"
      "\<not> previouslySinned innocent"
      "(\<forall> x. makesPenitentialConfession x \<longrightarrow> previouslySinned x)"
  shows "hasHabit innocent \<and> \<not> makesPenitentialConfession innocent"
  using assms by blast

lemma a_freely_chosen_graced_act_can_also_be_a_sacramental_remedy:
  fixes act :: "'e"
    and proceedsFromGracedChoice appointedRemedy virtuous sacramental :: "'e \<Rightarrow> bool"
  assumes "proceedsFromGracedChoice act"
      "appointedRemedy act"
      "(\<forall> x. proceedsFromGracedChoice x \<longrightarrow> virtuous x)"
      "(\<forall> x. appointedRemedy x \<longrightarrow> sacramental x)"
  shows "(\<exists> x. virtuous x \<and> sacramental x)"
  using assms by blast

lemma the_argument_for_hope_as_eliciting_virtue_requires_every_motive_to_be_an_eliciting_principle:
  fixes hope :: "'e"
    and movesToConfession elicitsConfession :: "'e \<Rightarrow> bool"
  assumes "movesToConfession hope"
      "(\<forall> x. movesToConfession x \<longrightarrow> elicitsConfession x)"
  shows "elicitsConfession hope"
  using assms by blast

lemma the_inference_to_temperance_depends_on_treating_shame_as_the_eliciting_cause:
  fixes shame :: "'e"
    and associatedWithTemperance elicits :: "'e \<Rightarrow> bool"
    and actOfTemperance :: "bool"
  assumes "associatedWithTemperance shame"
      "elicits shame"
      "(\<forall> x. associatedWithTemperance x \<longrightarrow> elicits x \<longrightarrow> actOfTemperance)"
  shows "actOfTemperance"
  using assms by blast

lemma the_argument_from_wisdom_to_excluding_penance_requires_an_exclusive_appropriation:
  fixes confession :: "'e"
    and associatedWithWisdom actOfPenance :: "'e \<Rightarrow> bool"
  assumes "associatedWithWisdom confession"
      "(\<forall> x. associatedWithWisdom x \<longrightarrow> \<not> actOfPenance x)"
  shows "\<not> actOfPenance confession"
  using assms by blast

lemma different_creedal_motives_would_separate_the_virtues_if_each_act_shared_the_motive_of_every_part:
  fixes confession penance :: "'e"
    and principallyMovedByJudgment :: "'e \<Rightarrow> bool"
  assumes "principallyMovedByJudgment penance"
      "\<not> principallyMovedByJudgment confession"
  shows "confession \<noteq> penance"
  using assms by metis

lemma mere_truthful_self_manifestation_would_fix_the_eliciting_virtue_only_under_an_exhaustive_criterion:
  fixes confession :: "'e"
    and manifestsTruth elicitedByTruthAlone :: "'e \<Rightarrow> bool"
  assumes "manifestsTruth confession"
      "(\<forall> x. manifestsTruth x \<longrightarrow> elicitedByTruthAlone x)"
  shows "elicitedByTruthAlone confession"
  using assms by blast

lemma the_specific_end_of_removing_a_fault_connects_confession_with_penance:
  fixes act :: "'e"
    and orderedToRemovalOfFault actOfPenance :: "'e \<Rightarrow> bool"
  assumes "orderedToRemovalOfFault act"
      "(\<forall> x. orderedToRemovalOfFault x \<longrightarrow> actOfPenance x)"
  shows "actOfPenance act"
  using assms by blast

lemma commanding_confession_does_not_require_hope_to_elicit_it:
  fixes hope :: "'e"
    and commandsConfession elicitsConfession :: "'e \<Rightarrow> bool"
  assumes "commandsConfession hope"
      "\<not> elicitsConfession hope"
  shows "\<not> ((\<forall> x. commandsConfession x \<longrightarrow> elicitsConfession x))"
  using assms by blast

lemma a_difficulty_that_inhibits_speech_can_share_in_satisfaction_without_eliciting_the_speech:
  fixes shame :: "'e"
    and impedesAvowal contributesToPenalty elicitsAvowal :: "'e \<Rightarrow> bool"
  assumes "impedesAvowal shame"
      "contributesToPenalty shame"
      "(\<forall> x. impedesAvowal x \<longrightarrow> \<not> elicitsAvowal x)"
  shows "contributesToPenalty shame \<and> \<not> elicitsAvowal shame"
  using assms by blast

lemma different_parts_of_penance_may_be_appropriated_to_different_attributes:
  fixes contrition confession satisfaction :: "'e"
    and goodness wisdom power :: "'f"
    and appropriatedTo :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "appropriatedTo contrition goodness"
      "appropriatedTo confession wisdom"
      "appropriatedTo satisfaction power"
  shows "(\<exists> x y z. appropriatedTo x goodness \<and> appropriatedTo y wisdom \<and> appropriatedTo z power)"
  using assms by blast

lemma the_primary_motive_of_a_part_can_differ_from_the_motive_named_for_the_whole_through_another_part:
  fixes confession contrition :: "'e"
    and chieflyMovesByHope :: "'e \<Rightarrow> bool"
  assumes "chieflyMovesByHope confession"
      "\<not> chieflyMovesByHope contrition"
  shows "confession \<noteq> contrition"
  using assms by metis

end
