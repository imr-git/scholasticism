theory Aquinas_SupplementCompassionAndTheObjectOfJoy
  imports Aquinas_SupplementExtentAndDegreesOfBeatitude
begin

lemma an_argument_from_greater_distance_requires_the_access_rule_to_be_monotone_in_that_distance:
  fixes near far :: "nat"
    and accessible :: "nat \<Rightarrow> bool"
  assumes "near < far"
    "\<not> accessible near"
    "\<forall> x y. x < y \<longrightarrow> accessible y \<longrightarrow> accessible x"
  shows "\<not> accessible far"
  using assms(1,2) assms(3)[rule_format, where x=near and y=far] by blast

lemma excluding_a_flaw_in_the_act_excludes_an_ugly_object_only_if_the_objects_fault_passes_to_the_act:
  fixes misery :: "'kind"
    and ugly seen :: "'kind \<Rightarrow> bool"
    and flawed :: "bool"
  assumes "ugly misery"
    "\<forall> k. ugly k \<longrightarrow> seen k \<longrightarrow> flawed"
    "\<not> flawed"
  shows "\<not> seen misery"
  using assms by auto

lemma isaiahs_narrative_gives_recognition_and_praise_on_the_glosss_reading_of_going_out:
  fixes elect :: "'person"
    and goesOut manifestKnowledge praises :: "'person \<Rightarrow> bool"
  assumes "goesOut elect"
    "\<forall> p. goesOut p \<longrightarrow> manifestKnowledge p"
    "\<forall> p. manifestKnowledge p \<longrightarrow> praises p"
  shows "manifestKnowledge elect \<and> praises elect"
  using assms by auto

lemma comparison_with_an_opposed_condition_can_contribute_to_gratitude_when_it_clarifies_a_good_received:
  fixes gratitude comparison apprehension :: "bool"
  assumes "gratitude"
    "gratitude \<longrightarrow> comparison"
    "comparison \<longrightarrow> apprehension"
  shows "apprehension \<and> gratitude"
  using assms by auto

lemma limits_of_natural_information_leave_open_knowledge_available_by_disclosure:
  fixes fact :: "'kind"
    and natural revealed known :: "'kind \<Rightarrow> bool"
  assumes "\<not> natural fact \<and> revealed fact"
    "\<forall> k. revealed k \<longrightarrow> known k"
  shows "known fact \<and> \<not> natural fact"
  using assms by auto

lemma a_perfect_act_of_knowing_can_have_an_object_lacking_a_perfection_of_its_own:
  fixes god :: "'person"
    and uglyObject :: "'kind"
    and ugly :: "'kind \<Rightarrow> bool"
    and knows :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and perfect :: "'person \<Rightarrow> bool"
  assumes "perfect god \<and> knows god uglyObject"
    "ugly uglyObject"
  shows "\<not> (\<forall> p k. knows p k \<longrightarrow> ugly k \<longrightarrow> \<not> perfect p)"
  using assms by blast

lemma charity_yields_compassion_for_this_case_only_if_its_relation_to_compassion_is_unrestricted:
  fixes finalCase :: "'kind"
    and compassion :: "'kind \<Rightarrow> bool"
    and charity :: "bool"
  assumes "charity"
    "\<forall> k. charity \<longrightarrow> compassion k"
  shows "compassion finalCase"
  using assms by auto

lemma the_comparison_with_divine_mercy_requires_the_compared_recipient_and_condition_to_be_preserved:
  fixes towardWayfarer saintTowardWayfarer saintTowardFinal :: "bool"
  assumes "towardWayfarer"
    "towardWayfarer \<longrightarrow> saintTowardWayfarer"
    "saintTowardWayfarer \<longrightarrow> saintTowardFinal"
  shows "saintTowardFinal"
  using assms by auto

lemma compassion_as_sharing_anothers_misery_is_excluded_by_the_stipulated_immunity_from_misery:
  fixes sharesMisery affectiveCompassion :: "bool"
  assumes "\<not> sharesMisery"
    "affectiveCompassion \<longrightarrow> sharesMisery"
  shows "\<not> affectiveCompassion"
  using assms by auto

lemma the_eligibility_of_relief_distinguishes_compassion_for_a_wayfarer_from_the_final_case:
  fixes living finalCase :: "'kind"
    and justicePermits chooses affective :: "'kind \<Rightarrow> bool"
  assumes "justicePermits living \<and> \<not> justicePermits finalCase"
    "\<forall> k. justicePermits k \<longrightarrow> chooses k"
    "\<forall> k. chooses k \<longrightarrow> justicePermits k"
    "\<forall> k. affective k \<longrightarrow> chooses k"
  shows "chooses living \<and> \<not> chooses finalCase \<and> \<not> affective finalCase"
  using assms by auto

lemma a_conditional_willingness_to_relieve_can_be_preserved_without_an_actual_wish_to_reverse_a_final_judgment:
  fixes finalCase :: "'kind"
    and justicePermits favors :: "'kind \<Rightarrow> bool"
  assumes "\<forall> k. justicePermits k \<longrightarrow> favors k"
    "\<forall> k. favors k \<longrightarrow> justicePermits k"
    "\<not> justicePermits finalCase"
  shows "(justicePermits finalCase \<longrightarrow> favors finalCase) \<and> \<not> favors finalCase"
  using a_conditional_readiness_to_help_does_not_entail_an_actual_wish_against_justice[where finalState=finalCase and justiceAdmits=justicePermits and favorsRelease=favors, OF assms] .

lemma the_possible_mitigation_below_desert_in_this_reply_is_distinct_from_release:
  fixes penalty :: "nat \<Rightarrow> nat"
    and desert :: "nat"
  assumes "\<forall> t. 0 < penalty t"
    "\<forall> t. penalty t < desert"
  shows "(\<forall> t. penalty t < desert) \<and> \<not> (\<exists> t. penalty t = 0)"
  using punishment_less_than_desert_can_continue_without_final_release[where penalty=penalty and desert=desert, OF assms] .

lemma absence_of_hatred_excludes_delight_in_anothers_evil_under_that_description:
  fixes hatred delightedInEvil :: "bool"
  assumes "\<not> hatred"
    "delightedInEvil \<longrightarrow> hatred"
  shows "\<not> delightedInEvil"
  using assms by auto

lemma conformity_of_affection_excludes_delight_in_punishment_under_the_same_description_that_is_denied_of_god:
  fixes divinePleasure humanPleasure :: "bool"
  assumes "\<not> divinePleasure"
    "humanPleasure \<longrightarrow> divinePleasure"
  shows "\<not> humanPleasure"
  using assms by auto

lemma a_censured_attitude_in_a_wayfarer_is_excluded_in_glory_if_the_same_attitude_is_in_view:
  fixes pleasure :: "'kind"
    and culpable presentInGlory :: "'kind \<Rightarrow> bool"
  assumes "culpable pleasure"
    "\<forall> k. presentInGlory k \<longrightarrow> \<not> culpable k"
  shows "\<not> presentInGlory pleasure"
  using assms by auto

lemma the_psalms_sequence_can_place_joy_at_the_occasion_of_judgment_without_identifying_anothers_pain_as_its_object:
  fixes just :: "'person"
    and witnesses rejoices :: "'person \<Rightarrow> bool"
  assumes "witnesses just"
    "\<forall> p. witnesses p \<longrightarrow> rejoices p"
  shows "\<exists> p. witnesses p \<and> rejoices p"
  using assms by auto

lemma reading_the_satiety_of_vision_as_refreshment_supplies_the_connection_to_joy:
  fixes witness :: "'person"
    and fullVision refresh joy :: "'person \<Rightarrow> bool"
  assumes "fullVision witness"
    "\<forall> p. fullVision p \<longrightarrow> refresh p"
    "\<forall> p. refresh p \<longrightarrow> joy p"
  shows "joy witness"
  using assms by auto

lemma justice_and_deliverance_can_be_objects_of_joy_at_an_event_without_its_suffering_being_an_object_of_joy:
  fixes justice deliverance suffering :: "'kind"
    and attached rejoicedIn :: "'kind \<Rightarrow> bool"
  assumes "rejoicedIn justice \<and> rejoicedIn deliverance"
    "attached suffering \<and> \<not> rejoicedIn suffering"
  shows "(rejoicedIn justice \<and> rejoicedIn deliverance) \<and> \<not> (\<forall> k. attached k \<longrightarrow> rejoicedIn k)"
  using assms by auto

lemma joy_in_a_good_expected_from_ones_own_trial_is_distinct_from_joy_in_the_affliction_itself:
  fixes trial fruit :: "'kind"
    and welcomes :: "'kind \<Rightarrow> bool"
  assumes "\<not> welcomes trial"
    "welcomes fruit"
  shows "fruit \<noteq> trial"
  using assms by auto

lemma divine_approval_of_an_ordered_judgment_does_not_transfer_to_suffering_as_such:
  fixes order suffering :: "'kind"
    and approved :: "'kind \<Rightarrow> bool"
  assumes "approved order"
    "\<not> approved suffering"
  shows "order \<noteq> suffering"
  using assms by auto

lemma a_spontaneous_passion_can_be_a_sign_of_good_disposition_without_furnishing_the_rule_for_a_perfected_will:
  fixes shame :: "'kind"
    and good priorJudgment perfected :: "'kind \<Rightarrow> bool"
  assumes "good shame \<and> \<not> priorJudgment shame"
    "\<forall> k. perfected k \<longrightarrow> priorJudgment k"
  shows "good shame \<and> \<not> perfected shame"
  using assms by auto

end
