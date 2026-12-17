theory Job_And_The_Man_Born_Blind
  imports Nathan_The_Pardon_And_The_Debt_Of_Satisfaction
begin

lemma the_man_born_blind_refutes_the_disciples_disjunction_of_a_personal_offense_and_a_parental_offense_as_the_cause_of_every_such_condition:
  fixes child parent :: "'p"
    and blind :: "'p \<Rightarrow> bool"
    and faultExplains :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "blind child"
    "\<not> faultExplains child child \<and> \<not> faultExplains parent child"
  shows "blind child \<and> \<not> (faultExplains child child \<or> faultExplains parent child) \<and> \<not> (\<forall> p. blind p \<longrightarrow> faultExplains p p)"
  using assms by blast

lemma equal_loss_of_the_original_preserving_gift_can_leave_unequal_bodily_conditions_even_among_subjects_whose_fault_has_been_remitted:
  fixes child other :: "'p"
    and removal :: "'p \<Rightarrow> 'i"
    and constitution :: "'p \<Rightarrow> 'n"
    and resulting :: "'n \<Rightarrow> 'e"
    and effect :: "'p \<Rightarrow> 'e"
    and pardoned :: "'p \<Rightarrow> bool"
  assumes "removal child = removal other"
    "\<forall> p. effect p = resulting (constitution p)"
    "resulting (constitution child) \<noteq> resulting (constitution other)"
    "pardoned child \<and> pardoned other"
  shows "(pardoned child \<and> pardoned other \<and> effect child \<noteq> effect other) \<and> \<not> (\<forall> p q. removal p = removal q \<longrightarrow> effect p = effect q)"
proof -
 note h = the_same_removal_can_leave_different_effects_when_what_was_previously_protected_has_different_properties[where first=child and second=other and removal=removal and constitution=constitution and resulting=resulting and effect=effect, OF assms(1-3)]
 from h assms(4) show ?thesis by blast
qed

lemma job_and_the_psalmists_prosperous_wrongdoer_prevent_temporal_success_from_serving_as_a_test_for_justice:
  fixes wrongdoer sufferer :: "'p"
    and thrives just afflicted :: "'p \<Rightarrow> bool"
  assumes "thrives wrongdoer \<and> \<not> just wrongdoer"
    "just sufferer \<and> afflicted sufferer"
  shows "\<not> (\<forall> p. thrives p \<longrightarrow> just p) \<and> \<not> (\<forall> p. afflicted p \<longrightarrow> \<not> just p)"
  using assms by blast

lemma the_psalmists_external_prosperity_can_coexist_with_growing_pride_while_temporal_hardship_can_coexist_with_fortitude:
  fixes wealthy steadfast :: "'p"
    and rich proud tested resolute :: "'p \<Rightarrow> bool"
  assumes "rich wealthy \<and> proud wealthy"
    "tested steadfast \<and> resolute steadfast"
  shows "\<not> (\<forall> p. rich p \<longrightarrow> \<not> proud p) \<and> \<not> (\<forall> p. tested p \<longrightarrow> \<not> resolute p)"
  using assms by blast

lemma peters_pair_of_claims_about_christs_suffering_and_sinlessness_excludes_an_inference_from_suffering_to_the_sufferers_own_fault:
  fixes Christ :: "'p"
    and suffers guilty :: "'p \<Rightarrow> bool"
  assumes "suffers Christ"
    "\<not> guilty Christ"
  shows "(suffers Christ \<and> \<not> guilty Christ) \<and> \<not> (\<forall> p. suffers p \<longrightarrow> guilty p)"
  using assms by blast

lemma bearing_satisfaction_for_the_offense_of_another_identifies_the_beneficiary_without_assigning_the_offense_to_the_bearer:
  fixes Christ debtor :: "'p"
    and guilty :: "'p \<Rightarrow> bool"
    and bearsFor :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "guilty debtor"
    "\<not> guilty Christ"
    "bearsFor Christ debtor"
  shows "(bearsFor Christ debtor \<and> Christ \<noteq> debtor) \<and> \<not> (\<forall> p q. bearsFor p q \<longrightarrow> guilty p)"
  using assms by metis

lemma eliphazs_claim_about_the_innocent_does_not_survive_a_widening_from_strict_penalty_to_every_temporal_affliction:
  fixes Job :: "'p"
    and strictlyPunished guilty afflicted :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. strictlyPunished p \<longrightarrow> guilty p"
    "afflicted Job"
    "\<not> guilty Job"
  shows "(afflicted Job \<and> \<not> strictlyPunished Job) \<and> \<not> (\<forall> p. afflicted p \<longrightarrow> guilty p)"
  using assms by blast

lemma a_burden_that_serves_a_greater_good_can_be_medicinal_without_proving_present_personal_guilt_in_the_recipient:
  fixes trial :: "'e"
    and burdensome forGrowth personalRetribution medicinal :: "'e \<Rightarrow> bool"
  assumes "burdensome trial \<and> forGrowth trial"
    "\<not> personalRetribution trial"
    "\<forall> e. burdensome e \<longrightarrow> forGrowth e \<longrightarrow> medicinal e"
  shows "(medicinal trial \<and> \<not> personalRetribution trial) \<and> \<not> (\<forall> e. burdensome e \<longrightarrow> personalRetribution e)"
proof -
 note h = a_medicinal_trial_does_not_infer_a_personal_fault[where burdensome=burdensome and forGrowth=forGrowth and personalRetribution=personalRetribution and medicinal=medicinal and a=trial, OF assms]
 from h assms(1) show ?thesis by blast
qed

end
