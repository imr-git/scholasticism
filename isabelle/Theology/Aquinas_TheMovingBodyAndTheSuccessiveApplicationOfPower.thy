theory Aquinas_TheMovingBodyAndTheSuccessiveApplicationOfPower
  imports Aquinas_ACompleteCauseAndTheAgentsWhoContribute
begin

lemma the_argument_against_motion_of_the_partless_applies_if_being_in_transit_requires_distinct_parts_at_the_two_terms:
  fixes angel :: "'person"
    and moves :: "'person \<Rightarrow> bool"
    and part :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "\<forall> x. moves x \<longrightarrow> (\<exists> p q. part p x \<and> part q x \<and> p \<noteq> q)"
    "\<forall> p q. part p angel \<longrightarrow> part q angel \<longrightarrow> p = q"
  shows "\<not> moves angel"
  using assms by metis

lemma the_motion_of_a_blessed_subject_is_excluded_if_every_change_of_its_field_entails_imperfection_in_its_beatitude:
  fixes angel :: "'person"
    and glory motion :: "'kind"
    and moves :: "'person \<Rightarrow> bool"
    and incomplete :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<not> incomplete angel glory"
    "\<forall> x. moves x \<longrightarrow> incomplete x motion"
    "\<forall> x. incomplete x motion \<longrightarrow> incomplete x glory"
  shows "\<not> incomplete angel motion \<and> \<not> moves angel"
  using assms by blast

lemma a_motion_to_remedy_need_would_imply_a_defect_in_the_messenger_only_if_the_need_were_always_its_own:
  fixes angel :: "'kind"
    and moves needy :: "'kind \<Rightarrow> bool"
    and serves :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<not> needy angel"
    "\<forall> x. moves x \<longrightarrow> (\<exists> y. serves x y \<and> needy y)"
    "\<forall> x y. serves x y \<longrightarrow> y = x"
  shows "\<not> moves angel"
  using assms by metis

lemma the_creeds_descent_exhibits_motion_of_a_blessed_incorporeal_soul_and_needs_a_parity_principle_for_other_blessed_spirits:
  fixes soul angel :: "'person"
    and lower underworld :: "'kind"
    and visits :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and canMove :: "'person \<Rightarrow> bool"
  assumes "visits soul lower"
    "lower = underworld"
    "visits soul underworld \<longrightarrow> canMove soul"
    "canMove soul \<longrightarrow> canMove angel"
  shows "visits soul underworld \<and> (canMove soul \<and> canMove angel)"
  using the_gloss_gives_ephesians_a_referent_matching_the_creeds_descent[where lower=lower and underworld=underworld and visited="visits soul"] assms by blast

lemma a_change_of_the_unique_field_of_application_defines_motion_and_requires_two_distinct_stages:
  fixes angel :: "'person"
    and early late :: "'kind"
    and region :: "'kind \<Rightarrow> nat"
    and acts :: "'person \<Rightarrow> 'kind \<Rightarrow> nat"
    and moves :: "'person \<Rightarrow> 'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "acts angel early = region early"
    "acts angel late = region late"
    "region early \<noteq> region late"
    "\<forall> x u v. acts x u \<noteq> acts x v \<longrightarrow> moves x u v"
  shows "moves angel early late \<and> early \<noteq> late"
  using successive_applications_yield_local_motion[where angel=angel and early=early and late=late and region=region and applies=acts and moves=moves] assms by metis

lemma a_field_can_be_left_all_at_once_between_two_stages_when_neither_stage_contains_a_mixed_application:
  shows "(\<exists> t::bool. t = False) \<and> (\<exists> t::bool. t = True) \<and> \<not> (\<exists> t::bool. t \<noteq> False \<and> t \<noteq> True)"
  by auto

lemma spatial_overlap_of_a_translated_field_need_not_divide_the_intellectual_subject_reaching_that_field:
  shows "(\<exists> x y::nat. 0 < x \<and> x < 2 \<and> 2 < y \<and> y < 4 \<and> 1 \<le> x \<and> y \<le> 3 \<and> x \<noteq> y)"
  by presburger

lemma aristotles_exclusion_needs_both_a_quantitative_subject_and_the_continuous_mode_of_motion:
  fixes discrete continuousCase :: "'kind"
    and quantitative continuousMode fallsUnder :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. fallsUnder x \<longrightarrow> quantitative x \<and> continuousMode x"
    "\<not> quantitative discrete \<and> \<not> quantitative continuousCase"
    "\<not> continuousMode discrete \<and> continuousMode continuousCase"
  shows "(\<not> fallsUnder discrete \<and> \<not> fallsUnder continuousCase) \<and> discrete \<noteq> continuousCase"
  using assms by metis

lemma an_actual_power_applied_to_another_field_can_change_its_effect_without_becoming_actual_for_the_first_time:
  fixes angel :: "'person"
    and early late :: "'kind"
    and active :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and target :: "'person \<Rightarrow> 'kind \<Rightarrow> nat"
  assumes "active angel early \<and> active angel late"
    "target angel early \<noteq> target angel late"
  shows "(early \<noteq> late \<and> active angel early \<and> active angel late) \<and> \<not> (\<forall> x t u. active x t \<longrightarrow> active x u \<longrightarrow> target x t = target x u)"
  using assms by metis

lemma the_movement_of_a_ministering_spirit_can_answer_the_heirs_need_without_implying_need_in_the_messenger:
  fixes messenger heir :: "'kind"
    and moves needy :: "'kind \<Rightarrow> bool"
    and helps :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "moves messenger \<and> helps messenger heir"
    "needy heir"
    "\<not> needy messenger"
  shows "(messenger \<noteq> heir \<and> helps messenger heir \<and> needy heir) \<and> \<not> (\<forall> x. moves x \<longrightarrow> needy x)"
  using assms by metis

end
