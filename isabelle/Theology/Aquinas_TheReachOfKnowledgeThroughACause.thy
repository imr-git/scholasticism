theory Aquinas_TheReachOfKnowledgeThroughACause
  imports Aquinas_KnowingATriangleAndComprehendingGod
begin

lemma knowing_the_omniscient_one_does_not_transfer_each_known_truth_without_a_disclosure_rule:
  fixes god blessed :: "'person"
    and knows :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and sees :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "sees blessed god"
    "\<forall> k. knows god k"
    "\<forall> p q k. sees p q \<longrightarrow> knows q k \<longrightarrow> knows p k"
  shows "\<forall> k. knows blessed k"
  using assms by auto

lemma the_mirror_objection_needs_every_content_of_a_seen_mirror_to_be_disclosed_to_this_seer:
  fixes mirror :: "'kind"
    and possible :: "'kind \<Rightarrow> bool"
    and containedIn :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and sees :: "'kind \<Rightarrow> bool"
  assumes "sees mirror"
    "\<forall> k. possible k \<longrightarrow> containedIn k mirror"
    "\<forall> k m. sees m \<longrightarrow> containedIn k m \<longrightarrow> sees k"
  shows "\<forall> k. possible k \<longrightarrow> sees k"
  using assms by auto

lemma the_aristotelian_lesser_object_argument_concludes_a_capacity_for_each_effect:
  fixes god :: "'kind"
    and effect understands canUnderstand :: "'kind \<Rightarrow> bool"
    and lesser :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "understands god"
    "\<forall> k. effect k \<longrightarrow> lesser k god"
    "\<forall> k m. understands m \<longrightarrow> lesser k m \<longrightarrow> canUnderstand k"
  shows "\<forall> k. effect k \<longrightarrow> canUnderstand k"
  using assms by auto

lemma the_desire_argument_needs_every_possible_item_to_belong_to_what_must_be_known_for_rest:
  fixes relevant trueItem known :: "'kind \<Rightarrow> bool"
    and happy :: "bool"
  assumes "happy"
    "\<forall> k. happy \<longrightarrow> relevant k \<longrightarrow> known k"
    "\<forall> k. trueItem k \<longrightarrow> relevant k"
  shows "\<forall> k. trueItem k \<longrightarrow> known k"
  using assms by auto

lemma the_lower_angels_prior_ignorance_is_a_counterexample_to_universal_omniscience_in_vision:
  fixes lower :: "'person"
    and lesson :: "'kind"
    and seesGod :: "'person \<Rightarrow> bool"
    and knows :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "seesGod lower"
    "\<not> knows lower lesson"
  shows "\<not> (\<forall> p. seesGod p \<longrightarrow> (\<forall> k. knows p k))"
  using assms by auto

lemma finite_light_and_the_exhaustion_of_a_causal_power_together_leave_a_possible_effect_unseen:
  fixes created comprehends unlimited :: "'person \<Rightarrow> bool"
    and possible :: "'kind \<Rightarrow> bool"
    and sees :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> p. created p \<longrightarrow> \<not> unlimited p"
    "\<forall> p. comprehends p \<longrightarrow> unlimited p"
    "\<forall> p. (\<forall> k. possible k \<longrightarrow> sees p k) \<longrightarrow> comprehends p"
  shows "\<forall> p. created p \<longrightarrow> (\<exists> k. possible k \<and> \<not> sees p k)"
  using all_possible_effects_would_comprehend_power[OF assms(3) vision_falls_short_of_comprehension[OF assms(1,2)]] .

lemma the_completeness_of_the_object_and_the_limits_of_the_seer_have_different_quantifiers:
  fixes hidden :: "'kind"
    and present knowableThrough seen :: "'kind \<Rightarrow> bool"
  assumes "\<forall> k. present k \<longrightarrow> knowableThrough k"
    "present hidden \<and> \<not> seen hidden"
  shows "(\<exists> k. knowableThrough k \<and> \<not> seen k) \<and> \<not> (\<forall> k. present k \<longrightarrow> seen k)"
  using assms by auto

lemma seeing_a_mirror_incompletely_allows_an_unseen_content_when_exhaustiveness_requires_comprehension:
  fixes appears seen :: "'kind \<Rightarrow> bool"
    and seesMirror comprehendsMirror :: "bool"
  assumes "seesMirror \<and> \<not> comprehendsMirror"
    "(\<forall> k. appears k \<longrightarrow> seen k) \<longrightarrow> comprehendsMirror"
  shows "seesMirror \<and> \<not> (\<forall> k. appears k \<longrightarrow> seen k)"
  using assms by auto

lemma different_sets_of_effects_can_be_seen_despite_identity_of_the_greater_object:
  fixes first second :: "'person"
    and further :: "'kind"
    and seesGod :: "'person \<Rightarrow> bool"
    and seesEffect :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "seesGod first \<and> seesGod second"
    "\<forall> k. seesEffect first k \<longrightarrow> seesEffect second k"
    "seesEffect second further \<and> \<not> seesEffect first further"
  shows "(\<forall> k. seesEffect first k \<longrightarrow> seesEffect second k) \<and> \<not> (\<forall> k. seesEffect second k \<longrightarrow> seesEffect first k) \<and> seesGod first \<and> seesGod second"
  using assms by auto

lemma knowing_each_truth_required_for_beatitude_is_compatible_with_ignorance_of_a_further_contingency:
  fixes god hidden :: "'kind"
    and p :: "'person"
    and elect :: "'person \<Rightarrow> bool"
    and required :: "'kind \<Rightarrow> bool"
    and knows :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and containedIn :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> x. elect x \<longrightarrow> knows x god"
    "\<forall> k. required k \<longrightarrow> containedIn k god"
    "\<forall> x k. elect x \<longrightarrow> knows x god \<longrightarrow> containedIn k god \<longrightarrow> knows x k"
    "elect p"
    "\<not> knows p hidden"
  shows "(\<forall> k. required k \<longrightarrow> knows p k) \<and> \<not> required hidden"
  using knowing_the_trinity_covers_each_beatific_truth_on_the_reported_schools_assumption_about_their_order[where trinity=god and elect=elect and beatific=required and knows=knows and containedIn=containedIn, OF assms(1,2,3)] assms(4,5) by blast

end
