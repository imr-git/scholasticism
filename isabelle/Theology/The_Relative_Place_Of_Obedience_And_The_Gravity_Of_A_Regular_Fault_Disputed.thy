theory The_Relative_Place_Of_Obedience_And_The_Gravity_Of_A_Regular_Fault_Disputed
  imports Continence_Obedience_The_Vow_And_The_Whole_Offering_Disputed
begin

lemma matthews_explicit_counsel_of_poverty_does_not_exclude_an_additional_requirement_within_the_command_to_follow:
  fixes called acceptsDirection :: "'a \<Rightarrow> bool"
    and relinquish follow :: "'a"
  assumes "called relinquish"
    "called follow"
    "called follow \<longrightarrow> acceptsDirection follow"
  shows "called relinquish \<and> acceptsDirection follow"
  using assms by blast

lemma peters_addition_that_the_disciples_followed_supplies_the_direction_of_will_distinct_from_the_relinquishment_of_property:
  fixes called acceptsDirection :: "'a \<Rightarrow> bool"
    and relinquish follow :: "'a"
  assumes "called relinquish"
    "called follow"
    "called follow \<longrightarrow> acceptsDirection follow"
  shows "called relinquish \<and> acceptsDirection follow"
  by (rule matthews_explicit_counsel_of_poverty_does_not_exclude_an_additional_requirement_within_the_command_to_follow[where called=called and acceptsDirection=acceptsDirection and relinquish=relinquish and follow=follow, OF assms])

lemma sirachs_comparison_with_weighed_goods_does_not_order_continence_above_every_other_virtue:
  fixes weighed :: "'a \<Rightarrow> bool"
    and rankedAbove :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and continence silver obedience :: "'a"
  assumes "weighed silver"
    "\<forall> a. weighed a \<longrightarrow> rankedAbove continence a"
    "\<not> rankedAbove continence obedience"
  shows "rankedAbove continence silver \<and> \<not> (\<forall> a. rankedAbove continence a)"
  using assms by blast

lemma the_comparison_with_gold_and_silver_leaves_the_relative_place_of_obedience_undecided:
  fixes weighed :: "'a \<Rightarrow> bool"
    and rankedAbove :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and continence silver obedience :: "'a"
  assumes "weighed silver"
    "\<forall> a. weighed a \<longrightarrow> rankedAbove continence a"
    "\<not> rankedAbove continence obedience"
  shows "rankedAbove continence silver \<and> \<not> (\<forall> a. rankedAbove continence a)"
  by (rule sirachs_comparison_with_weighed_goods_does_not_order_continence_above_every_other_virtue[where weighed=weighed and rankedAbove=rankedAbove and continence=continence and silver=silver and obedience=obedience, OF assms])

lemma exemption_from_this_superior_can_leave_the_obligation_of_obedience_in_force:
  fixes owes :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and religious localHead pontiff :: "'p"
  assumes "\<not> owes religious localHead"
    "owes religious pontiff"
  shows "\<not> owes religious localHead \<and> (\<exists> s. owes religious s) \<and> \<not> (\<forall> s. \<not> owes religious s)"
  by (rule a_hermit_or_exempt_superior_can_still_have_an_obligation_to_an_authority_outside_the_immediate_community[where owes=owes and hermit=religious and diocesan=localHead and pontiff=pontiff, OF assms])

lemma a_person_still_bound_to_the_higher_authority_has_received_no_dispensation_from_obedience_as_such:
  fixes owes :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and religious localHead pontiff :: "'p"
  assumes "\<not> owes religious localHead"
    "owes religious pontiff"
  shows "\<not> owes religious localHead \<and> (\<exists> s. owes religious s) \<and> \<not> (\<forall> s. \<not> owes religious s)"
  by (rule exemption_from_this_superior_can_leave_the_obligation_of_obedience_in_force[where owes=owes and religious=religious and localHead=localHead and pontiff=pontiff, OF assms])

lemma gregorys_comparison_ranks_the_offering_of_ones_own_will_by_the_worth_of_the_thing_offered:
  fixes gift :: "'a \<Rightarrow> 'g"
    and greater :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
    and preferred :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and obedience sacrifice :: "'a"
  assumes "greater (gift obedience) (gift sacrifice)"
    "\<forall> a b. greater (gift a) (gift b) \<longrightarrow> preferred a b"
  shows "preferred obedience sacrifice"
  using assms by blast

lemma the_apostles_example_of_broken_faith_requires_an_actual_breach_of_the_profession_to_apply_on_those_terms:
  fixes inRule commanded breaches grave :: "'a \<Rightarrow> bool"
    and custom :: "'a"
  assumes "inRule custom"
    "\<not> commanded custom"
    "\<not> breaches custom"
    "\<forall> a. grave a \<longrightarrow> commanded a \<or> breaches a"
  shows "\<exists> a. inRule a \<and> \<not> grave a"
  by (rule the_presence_of_a_practice_in_a_rule_does_not_alone_make_every_lapse_grave[where inRule=inRule and expresslyCommanded=commanded and breachesVow=breaches and gravelyWrongThroughObedience=grave and lapse=custom, OF assms])

lemma the_dominican_rule_can_assign_a_penalty_to_an_omission_while_its_occasion_introduces_a_different_ground_of_fault:
  fixes assessedPenalty faultByStatute contempt faultFromMotive :: "'a \<Rightarrow> bool"
    and omission :: "'a"
  assumes "assessedPenalty omission \<and> \<not> faultByStatute omission"
    "contempt omission"
    "\<forall> a. contempt a \<longrightarrow> faultFromMotive a"
  shows "assessedPenalty omission \<and> \<not> faultByStatute omission \<and> faultFromMotive omission"
  using assms by blast

lemma a_public_statute_can_provide_a_determinate_penalty_without_imposing_the_gravest_sanction:
  fixes written lesser greatest :: "'a \<Rightarrow> bool"
    and ordinance :: "'a"
  assumes "written ordinance"
    "lesser ordinance"
    "\<forall> a. lesser a \<longrightarrow> \<not> greatest a"
  shows "written ordinance \<and> \<not> (\<forall> a. written a \<longrightarrow> greatest a)"
  using assms by blast

lemma the_civil_comparison_distinguishes_a_provision_imposing_a_lesser_penalty_from_a_command_carrying_the_gravest_consequence:
  fixes written lesser greatest :: "'a \<Rightarrow> bool"
    and ordinance :: "'a"
  assumes "written ordinance"
    "lesser ordinance"
    "\<forall> a. lesser a \<longrightarrow> \<not> greatest a"
  shows "written ordinance \<and> \<not> (\<forall> a. written a \<longrightarrow> greatest a)"
  by (rule a_public_statute_can_provide_a_determinate_penalty_without_imposing_the_gravest_sanction[where written=written and lesser=lesser and greatest=greatest and ordinance=ordinance, OF assms])

lemma even_a_repeated_failure_at_every_observed_time_does_not_logically_establish_refusal_of_the_rules_authority:
  "\<exists>lapse refuses :: nat \<Rightarrow> bool. (\<forall>t. lapse t) \<and> \<not> (\<exists>t. refuses t)"
  by (rule exI[of _ "\<lambda>_. True"], rule exI[of _ "\<lambda>_. False"], simp)

lemma a_disposition_toward_future_contempt_can_coexist_with_a_present_lapse_from_anger:
  fixes fromAnger refuses disposes contemptuous :: "'a \<Rightarrow> bool"
    and lapse :: "'a"
  assumes "fromAnger lapse \<and> disposes lapse"
    "\<not> refuses lapse"
    "\<forall> a. contemptuous a \<longrightarrow> refuses a"
  shows "fromAnger lapse \<and> disposes lapse \<and> \<not> contemptuous lapse"
  using assms by blast

lemma gregorys_comparison_to_a_safe_harbor_and_the_objections_universal_rule_would_yield_incompatible_estimates_of_the_state:
  fixes listed grave :: "'a \<Rightarrow> bool"
    and perilous :: "bool"
  assumes "\<not> perilous"
    "(\<forall> a. listed a \<longrightarrow> grave a) \<longrightarrow> perilous"
  shows "\<not> (\<forall> a. listed a \<longrightarrow> grave a)"
  using assms by blast

lemma the_prayer_in_chronicles_for_the_imperfectly_purified_requires_a_distinction_between_weakness_and_contempt:
  fixes weakness ignorance withinExample :: "'a \<Rightarrow> bool"
    and failure refusal :: "'a"
  assumes "weakness failure"
    "\<forall> a. withinExample a \<longleftrightarrow> weakness a \<or> ignorance a"
    "\<not> weakness refusal \<and> \<not> ignorance refusal"
  shows "withinExample failure \<and> \<not> withinExample refusal"
  using assms by blast

lemma the_qualification_in_the_chronicles_example_prevents_applying_its_reason_to_a_case_of_deliberate_refusal:
  fixes weakness ignorance withinExample :: "'a \<Rightarrow> bool"
    and failure refusal :: "'a"
  assumes "weakness failure"
    "\<forall> a. withinExample a \<longleftrightarrow> weakness a \<or> ignorance a"
    "\<not> weakness refusal \<and> \<not> ignorance refusal"
  shows "withinExample failure \<and> \<not> withinExample refusal"
  by (rule the_prayer_in_chronicles_for_the_imperfectly_purified_requires_a_distinction_between_weakness_and_contempt[where weakness=weakness and ignorance=ignorance and withinExample=withinExample and failure=failure and refusal=refusal, OF assms])

lemma the_presence_of_good_works_in_jehoshaphats_case_does_not_alone_explain_the_motive_of_every_failing:
  fixes didGood rebuked weakMotive malicious :: "'p \<Rightarrow> bool"
    and king :: "'p"
  assumes "didGood king \<and> rebuked king"
    "weakMotive king"
    "\<forall> p. weakMotive p \<longrightarrow> \<not> malicious p"
  shows "didGood king \<and> rebuked king \<and> \<not> malicious king"
  using assms by blast

lemma a_rebuke_and_good_works_are_both_present_in_jehoshaphats_case_which_aquinas_assigns_to_weakness_of_affection:
  fixes didGood rebuked weakMotive malicious :: "'p \<Rightarrow> bool"
    and king :: "'p"
  assumes "didGood king \<and> rebuked king"
    "weakMotive king"
    "\<forall> p. weakMotive p \<longrightarrow> \<not> malicious p"
  shows "didGood king \<and> rebuked king \<and> \<not> malicious king"
  by (rule the_presence_of_good_works_in_jehoshaphats_case_does_not_alone_explain_the_motive_of_every_failing[where didGood=didGood and rebuked=rebuked and weakMotive=weakMotive and malicious=malicious and king=king, OF assms])

lemma the_universality_of_some_failing_in_james_does_not_imply_that_every_failing_is_obstinate:
  fixes falls recovers obstinate :: "'p \<Rightarrow> bool"
    and penitent :: "'p"
  assumes "falls penitent"
    "recovers penitent"
    "\<forall> p. recovers p \<longrightarrow> \<not> obstinate p"
  shows "falls penitent \<and> \<not> (\<forall> p. falls p \<longrightarrow> obstinate p)"
  using assms by blast

lemma the_ready_recovery_of_a_person_who_has_fallen_separates_that_case_from_the_obstinate_refusal_described_by_jeremiah:
  fixes falls recovers obstinate :: "'p \<Rightarrow> bool"
    and penitent :: "'p"
  assumes "falls penitent"
    "recovers penitent"
    "\<forall> p. recovers p \<longrightarrow> \<not> obstinate p"
  shows "falls penitent \<and> \<not> (\<forall> p. falls p \<longrightarrow> obstinate p)"
  by (rule the_universality_of_some_failing_in_james_does_not_imply_that_every_failing_is_obstinate[where falls=falls and recovers=recovers and obstinate=obstinate and penitent=penitent, OF assms])

lemma jeremiahs_grief_supports_the_comparison_of_faults_only_with_a_rule_connecting_the_intensity_of_grief_to_the_evil:
  fixes mournedMore worse comparable :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and publicFault other :: "'a"
  assumes "mournedMore publicFault other"
    "comparable publicFault other"
    "\<forall> a b. comparable a b \<longrightarrow> mournedMore a b \<longrightarrow> worse a b"
  shows "worse publicFault other"
  using assms by blast

end
