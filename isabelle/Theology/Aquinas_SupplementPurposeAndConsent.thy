theory Aquinas_SupplementPurposeAndConsent
  imports Aquinas_SupplementGradesAndNumbersOfFruit Virginity_And_Purpose
begin

lemma ordering_every_reward_by_remembered_difficulty_would_put_widowhood_first_on_the_objections_premises:
  fixes widow virgin :: "nat"
    and reward :: "nat \<Rightarrow> nat"
  assumes "virgin < widow"
    "\<forall> x y. x < y \<longrightarrow> reward x < reward y"
  shows "reward virgin < reward widow"
  using assms by auto

lemma a_marian_counterexample_would_defeat_an_exhaustive_rule_requiring_internal_conflict:
  fixes mary :: "'person"
    and perfect internallyContested crowned :: "'person \<Rightarrow> bool"
  assumes "perfect mary \<and> \<not> internallyContested mary"
    "\<forall> p. crowned p \<longrightarrow> internallyContested p"
  shows "\<not> (\<forall> p. perfect p \<longrightarrow> crowned p)"
  using assms by auto

lemma one_historical_exception_breaks_a_condition_requiring_praiseworthiness_in_every_period:
  fixes early :: "'kind"
    and praised :: "'kind \<Rightarrow> bool"
    and crown :: "bool"
  assumes "\<not> praised early"
    "crown \<longrightarrow> (\<forall> t. praised t)"
  shows "\<not> crown"
  using assms by auto

lemma assigning_loss_of_virtue_on_the_basis_of_what_a_persecutor_does_produces_the_objections_conflict:
  fixes injury involuntary moralLoss reward :: "bool"
  assumes "injury \<and> involuntary \<and> reward"
    "injury \<longrightarrow> involuntary \<longrightarrow> moralLoss"
    "moralLoss \<longrightarrow> \<not> reward"
  shows "False"
  using assms by auto

lemma a_natural_starting_condition_shared_by_all_cannot_alone_distinguish_recipients_of_a_special_reward:
  fixes other :: "'person"
    and bodily awarded :: "'person \<Rightarrow> bool"
  assumes "\<forall> p. bodily p"
    "\<not> awarded other"
  shows "\<not> (\<forall> p. bodily p \<longrightarrow> awarded p)"
  using assms by auto

lemma a_vow_requirement_for_one_grade_transfers_to_another_only_if_the_analogy_preserves_that_requirement:
  fixes widowsFruit virginsCrown :: "'kind"
    and requiresVow :: "'kind \<Rightarrow> bool"
  assumes "requiresVow widowsFruit"
    "requiresVow widowsFruit \<longrightarrow> requiresVow virginsCrown"
  shows "requiresVow virginsCrown"
  using assms by auto

lemma an_unchosen_condition_without_a_voluntary_purpose_cannot_alone_meet_the_objections_merit_criterion:
  fixes person :: "'person"
    and condition chosen :: "'person \<Rightarrow> bool"
  assumes "condition person"
    "\<not> chosen person"
  shows "\<not> (\<forall> p. condition p \<longrightarrow> chosen p)"
  using physical_condition_alone_does_not_determine_a_moral_purpose[where bodilyCondition=condition and enduringPurpose=chosen and person=person, OF assms] .

lemma the_glosss_allocation_of_the_new_song_connects_the_special_crown_to_the_singers:
  fixes follows sings givenSign :: "'person \<Rightarrow> bool"
  assumes "\<forall> p. follows p \<longrightarrow> sings p"
    "\<forall> p. sings p \<longrightarrow> givenSign p"
  shows "\<forall> p. follows p \<longrightarrow> givenSign p"
  using assms by auto

lemma the_prophetic_name_promises_a_distinctive_glory_on_the_glosss_reading_of_the_recipients:
  fixes chosen addressed promisedGlory :: "'person \<Rightarrow> bool"
  assumes "\<forall> p. chosen p \<longrightarrow> addressed p"
    "\<forall> p. addressed p \<longrightarrow> promisedGlory p"
  shows "\<forall> p. chosen p \<longrightarrow> promisedGlory p"
  using assms by auto

lemma unintended_unmarried_life_and_an_unvowed_deliberate_purpose_separate_the_competing_criteria:
  fixes intendedMarriage resolved :: "'person"
    and condition purpose vowed :: "'person \<Rightarrow> bool"
  assumes "condition intendedMarriage \<and> \<not> purpose intendedMarriage"
    "purpose resolved \<and> \<not> vowed resolved"
  shows "\<not> (\<forall> p. condition p \<longrightarrow> purpose p) \<and> \<not> (\<forall> p. purpose p \<longrightarrow> vowed p)"
  proof -
    have first: "\<not> (\<forall>p. condition p \<longrightarrow> purpose p)" using physical_condition_alone_does_not_determine_a_moral_purpose[where bodilyCondition=condition and enduringPurpose=purpose and person=intendedMarriage] assms(1) by blast
    show ?thesis using first assms(2) by blast
  qed

lemma opposed_sources_of_difficulty_do_not_force_a_single_ranking_of_total_difficulty:
  shows "(3::nat)+0 > 0+2 \<and> (2::nat)+0 < 0+3"
  by simp

lemma freedom_from_internal_inclination_is_compatible_with_resisting_an_external_temptation:
  fixes mary :: "'person"
    and inward outward contested :: "'person \<Rightarrow> bool"
  assumes "\<not> inward mary"
    "outward mary"
    "\<forall> p. outward p \<longrightarrow> contested p"
  shows "\<not> inward mary \<and> contested mary"
  using assms by auto

lemma a_change_in_the_ground_of_excellence_permits_different_judgments_under_different_ordinances:
  fixes innocence later :: "'kind"
    and added crown :: "'kind \<Rightarrow> bool"
  assumes "\<not> added innocence \<and> added later"
    "\<forall> t. crown t \<longleftrightarrow> added t"
  shows "\<not> crown innocence \<and> crown later"
  using assms by auto

lemma assault_without_consent_does_not_forfeit_the_victims_purpose_or_its_title:
  fixes survivor :: "'person"
    and assaulted consented keepsPurpose retained :: "'person \<Rightarrow> bool"
  assumes "assaulted survivor \<and> \<not> consented survivor \<and> keepsPurpose survivor"
    "\<forall> p. keepsPurpose p \<longrightarrow> \<not> consented p \<longrightarrow> retained p"
  shows "assaulted survivor \<and> retained survivor"
  using assms by auto

lemma an_inborn_material_condition_and_a_purpose_ascribed_to_grace_have_different_scopes:
  fixes person :: "'person"
    and naturalCondition deliberate :: "'person \<Rightarrow> bool"
  assumes "naturalCondition person"
    "\<not> deliberate person"
  shows "\<not> (\<forall> p. naturalCondition p \<longrightarrow> deliberate p)"
  using physical_condition_alone_does_not_determine_a_moral_purpose[where bodilyCondition=naturalCondition and enduringPurpose=deliberate and person=person, OF assms] .

lemma the_widows_enduring_purpose_can_meet_the_criterion_without_a_vow:
  fixes widow :: "'person"
    and purpose vowed fruit :: "'person \<Rightarrow> bool"
  assumes "purpose widow \<and> \<not> vowed widow"
    "\<forall> p. purpose p \<longrightarrow> fruit p"
  shows "\<exists> p. fruit p \<and> \<not> vowed p"
  using assms by auto

lemma two_agents_with_the_same_incapacity_can_differ_in_what_they_would_freely_choose:
  fixes first second :: "'person"
    and incapable wouldChoose title :: "'person \<Rightarrow> bool"
  assumes "incapable first \<and> incapable second"
    "wouldChoose first \<and> \<not> wouldChoose second"
    "\<forall> p. title p \<longleftrightarrow> wouldChoose p"
  shows "incapable first \<and> incapable second \<and> title first \<and> \<not> title second"
  using assms by auto

end
