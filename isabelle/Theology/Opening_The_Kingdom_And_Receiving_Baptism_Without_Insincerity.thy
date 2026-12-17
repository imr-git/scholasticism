theory Opening_The_Kingdom_And_Receiving_Baptism_Without_Insincerity
  imports The_Positive_Gifts_Of_Baptism_And_Their_Possession_In_Infancy
begin

lemma the_once_accomplished_opening_by_the_passion_excludes_another_opening_in_that_same_universal_respect:
  fixes kingdom :: "'g"
    and openNow requiresFreshUniversalOpening :: "'g \<Rightarrow> bool"
  assumes "openNow kingdom"
    "\<forall> g. openNow g \<longrightarrow> \<not> requiresFreshUniversalOpening g"
  shows "\<not> requiresFreshUniversalOpening kingdom"
  using assms by blast

lemma applying_the_power_of_the_passion_to_a_member_proves_a_personal_opening_under_the_universal_opening:
  fixes subject :: "'p"
    and fault debt barred shares :: "'p \<Rightarrow> bool"
  assumes "\<not> fault subject"
    "shares subject"
    "\<forall> p. shares p \<longrightarrow> \<not> debt p"
    "\<forall> p. barred p \<longrightarrow> fault p \<or> debt p"
  shows "\<not> barred subject"
proof -
  have release: "\<not> debt subject" using assms(2,3) by blast
  show ?thesis by (rule removing_both_fault_and_penal_debt_removes_the_specified_obstacle_to_entry[where candidate=subject and fault=fault and debt=debt and obstructed=barred, OF assms(1) release assms(4)])
qed

lemma a_baptism_before_the_passion_challenges_identification_of_its_effect_with_immediate_actual_entry:
  fixes early :: "'p"
    and baptized beforePassion entersThen :: "'p \<Rightarrow> bool"
  assumes "baptized early \<and> beforePassion early"
    "\<forall> p. beforePassion p \<longrightarrow> \<not> entersThen p"
  shows "\<not> (\<forall> p. baptized p \<longrightarrow> entersThen p)"
  using assms by blast

lemma in_a_pre_passion_case_a_certain_hope_of_entry_can_coexist_with_pardon_and_actual_waiting:
  fixes person :: "'p"
    and remedy cleansed rested awaiting entered :: "'p \<Rightarrow> bool"
  assumes "remedy person \<and> rested person"
    "\<forall> p. remedy p \<longrightarrow> cleansed p"
    "\<forall> p. rested p \<longrightarrow> awaiting p"
    "\<forall> p. awaiting p \<longrightarrow> \<not> entered p"
  shows "(cleansed person \<and> rested person \<and> awaiting person \<and> \<not> entered person) \<and> \<not> (\<forall> p. cleansed p \<longrightarrow> entered p)"
  by (rule bedes_expectant_rest_distinguishes_remission_from_immediate_entrance_into_heaven[where earlier=person and remedy=remedy and cleansed=cleansed and rested=rested and awaiting=awaiting and entered=entered, OF assms(1-4)])

lemma the_inference_from_mortality_to_an_unopened_kingdom_treats_every_penalty_like_a_purgatorial_obligation:
  fixes person :: "'p"
    and mortal penalty barred :: "'p \<Rightarrow> bool"
  assumes "mortal person"
    "\<forall> p. mortal p \<longrightarrow> penalty p"
    "\<forall> p. penalty p \<longrightarrow> barred p"
  shows "barred person"
  using assms by blast

lemma the_bodily_condition_that_ends_in_death_is_distinct_from_a_personal_barrier_to_entry:
  fixes person :: "'p"
    and mortal fault debt barred :: "'p \<Rightarrow> bool"
  assumes "mortal person"
    "\<not> fault person"
    "\<not> debt person"
    "\<forall> p. barred p \<longrightarrow> fault p \<or> debt p"
  shows "mortal person \<and> \<not> (\<forall> p. mortal p \<longrightarrow> barred p)"
proof -
  have openGate: "\<not> barred person" by (rule removing_both_fault_and_penal_debt_removes_the_specified_obstacle_to_entry[where candidate=person and fault=fault and debt=debt and obstructed=barred, OF assms(2-4)])
  show ?thesis using openGate assms(1) by blast
qed

lemma bedes_gloss_reads_the_open_heavens_at_the_jordan_as_a_sign_for_other_recipients:
  fixes christ recipient :: "'p"
    and neededOpening applicableSign :: "'p \<Rightarrow> bool"
  assumes "\<not> neededOpening christ"
    "applicableSign recipient"
    "neededOpening recipient"
  shows "applicableSign recipient \<and> christ \<noteq> recipient"
  using assms by metis

lemma one_recipient_can_have_a_particular_fault_remitted_that_another_recipient_never_had:
  fixes adult child :: "'p"
    and offense :: "'f"
    and has forgiven :: "'p \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "has adult offense \<and> \<not> has child offense"
    "\<forall> p f. forgiven p f \<longleftrightarrow> has p f"
  shows "forgiven adult offense \<and> \<not> forgiven child offense"
  using assms by blast

lemma a_common_rule_remitting_every_fault_present_can_extend_to_different_faults_in_different_people:
  fixes first second :: "'p"
    and extra :: "'f"
    and existed remitted :: "'p \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "existed first extra \<and> \<not> existed second extra"
    "\<forall> p f. existed p f \<longleftrightarrow> remitted p f"
  shows "(\<forall> p f. existed p f \<longrightarrow> remitted p f) \<and> remitted first extra \<and> \<not> remitted second extra"
  using assms by blast

lemma a_later_disparity_in_virtue_would_fix_the_initial_disparity_only_if_later_development_were_identical:
  fixes first second :: "'p"
    and initial later :: "'p \<Rightarrow> 'd"
  assumes "later first \<noteq> later second"
    "\<forall> x y. initial x = initial y \<longrightarrow> later x = later y"
  shows "initial first \<noteq> initial second"
  using assms by blast

lemma unequal_use_after_equal_initial_gifts_blocks_the_inference_back_from_later_virtue_alone:
  fixes first second :: "'p"
    and gift laterUse :: "'p \<Rightarrow> 'd"
  assumes "gift first = gift second"
    "laterUse first \<noteq> laterUse second"
  shows "\<not> (\<forall> p q. gift p = gift q \<longrightarrow> laterUse p = laterUse q)"
  by (rule equality_of_the_principal_effect_does_not_imply_equality_of_every_accompanying_gift[where first=first and second=second and properEffect=gift and additionalGift=laterUse, OF assms(1,2)])

lemma the_analogy_of_form_and_matter_predicts_unequal_gifts_only_if_the_comparison_measures_the_relevant_capacity:
  fixes a b :: "'p"
    and bodily relevant gift :: "'p \<Rightarrow> 'd"
  assumes "bodily a \<noteq> bodily b"
    "\<forall> x y. bodily x \<noteq> bodily y \<longrightarrow> relevant x \<noteq> relevant y"
    "\<forall> x y. relevant x \<noteq> relevant y \<longrightarrow> gift x \<noteq> gift y"
  shows "gift a \<noteq> gift b"
  using assms by blast

lemma different_bodily_dispositions_are_compatible_with_a_common_specific_form_in_the_infant_recipients:
  fixes a b :: "'p"
    and form :: "'p \<Rightarrow> 'k"
    and bodily :: "'p \<Rightarrow> 'd"
  assumes "form a = form b"
    "bodily a \<noteq> bodily b"
  shows "\<not> (\<forall> p q. form p = form q \<longrightarrow> bodily p = bodily q)"
  using assms by blast

lemma the_report_of_constantines_cure_would_show_that_some_accompanying_outcomes_vary:
  fixes emperor other :: "'p"
    and baptized recovered :: "'p \<Rightarrow> bool"
  assumes "baptized emperor \<and> recovered emperor"
    "baptized other \<and> \<not> recovered other"
  shows "(\<exists> p. baptized p \<and> recovered p) \<and> \<not> (\<forall> p. baptized p \<longrightarrow> recovered p)"
  using assms by blast

lemma a_reported_bodily_cure_need_not_be_a_proper_effect_of_the_sacrament:
  fixes cured uncured :: "'p"
    and baptized heals :: "'p \<Rightarrow> bool"
  assumes "baptized cured \<and> heals cured"
    "baptized uncured \<and> \<not> heals uncured"
  shows "heals cured \<and> \<not> (\<forall> p. baptized p \<longrightarrow> heals p)"
  using assms by blast

lemma one_baptism_and_equal_receptive_conditions_explain_equal_proper_effects_for_infants:
  fixes a b :: "'p"
    and condition effect :: "'p \<Rightarrow> 'd"
    and child :: "'p \<Rightarrow> bool"
  assumes "child a \<and> child b"
    "\<forall> x y. child x \<longrightarrow> child y \<longrightarrow> condition x = condition y"
    "\<forall> x y. condition x = condition y \<longrightarrow> effect x = effect y"
  shows "effect a = effect b"
  using assms by blast

lemma taking_every_instance_of_pauls_clothing_with_christ_as_saving_conformity_would_make_outward_reception_sufficient:
  fixes receives clothed justified :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. receives p \<longrightarrow> clothed p"
    "\<forall> p. clothed p \<longrightarrow> justified p"
  shows "\<forall> p. receives p \<longrightarrow> justified p"
  using assms by blast

lemma the_sacramental_clothing_of_galatians_three_and_conformity_by_grace_have_distinct_extensions:
  fixes insincere :: "'p"
    and baptized conforms indwelt outwardClothing :: "'p \<Rightarrow> bool"
  assumes "baptized insincere"
    "\<not> indwelt insincere"
    "\<forall> p. baptized p \<longrightarrow> outwardClothing p"
    "\<forall> p. conforms p \<longrightarrow> indwelt p"
  shows "(\<forall> p. baptized p \<and> conforms p \<longrightarrow> indwelt p) \<and> (outwardClothing insincere \<and> \<not> conforms insincere) \<and> \<not> (\<forall> p. baptized p \<longrightarrow> indwelt p)"
  by (rule the_two_readings_of_putting_on_christ_distinguish_conformity_in_grace_and_reception_of_the_sign[where insincere=insincere and baptized=baptized and conforms=conforms and indwelt=indwelt and outwardClothing=outwardClothing, OF assms(1-4)])

lemma the_power_to_change_an_opposed_will_would_remove_every_obstacle_if_always_exercised_at_reception:
  fixes candidate :: "'p"
    and removable persists :: "'p \<Rightarrow> bool"
  assumes "removable candidate"
    "\<forall> p. removable p \<longrightarrow> \<not> persists p"
  shows "\<not> persists candidate"
  using assms by blast

lemma the_power_to_change_the_will_and_its_actual_change_in_a_particular_recipient_are_different_claims:
  fixes candidate :: "'p"
    and removable altered opposed :: "'p \<Rightarrow> bool"
  assumes "removable candidate \<and> opposed candidate"
    "\<forall> p. altered p \<longrightarrow> \<not> opposed p"
  shows "removable candidate \<and> \<not> (\<forall> p. removable p \<longrightarrow> altered p)"
  using assms by blast

lemma a_comparison_of_the_gravity_of_faults_cannot_classify_an_obstacle_without_a_principle_linking_gravity_and_obstruction:
  fixes feigning graver :: "'f"
    and moreSerious :: "'f \<Rightarrow> 'f \<Rightarrow> bool"
    and obstructs :: "'f \<Rightarrow> bool"
  assumes "moreSerious graver feigning"
    "\<not> obstructs graver"
    "\<forall> g f. moreSerious g f \<longrightarrow> obstructs f \<longrightarrow> obstructs g"
  shows "\<not> obstructs feigning"
  using assms by blast

lemma an_actual_resolution_to_keep_a_mortal_fault_contradicts_the_professed_intention_to_leave_it:
  fixes person :: "'p"
    and professes adheres willsToLeave insincere :: "'p \<Rightarrow> bool"
  assumes "professes person"
    "adheres person"
    "\<forall> p. adheres p \<longrightarrow> \<not> willsToLeave p"
    "\<forall> p. professes p \<longrightarrow> \<not> willsToLeave p \<longrightarrow> insincere p"
  shows "insincere person \<and> \<not> willsToLeave person"
  using assms by blast

lemma opposition_to_the_effect_blocks_justification_on_the_reading_of_wisdom_one:
  fixes person :: "'p"
    and opposed embraces justified :: "'p \<Rightarrow> bool"
  assumes "opposed person"
    "\<forall> p. opposed p \<longrightarrow> \<not> embraces p"
    "\<forall> p. justified p \<longrightarrow> embraces p"
  shows "\<not> justified person"
  by (rule a_will_opposed_to_the_effect_blocks_justification_in_the_recipient[where person=person and opposesEffect=opposed and embracesEffect=embraces and justifiedByBaptism=justified, OF assms(1-3)])

end
