theory Quarrels_Their_Causes_And_Different_Measures_Of_Gravity_Disputed
  imports Praise_Correction_And_The_Occasion_Of_Another_Persons_Fault_Disputed Contention_And_Company
begin

lemma an_argument_from_discord_depends_on_identifying_verbal_quarrelling_with_the_loss_of_union_in_the_will:
  fixes quarrels discord opposesCharity :: "'a \<Rightarrow> bool"
    and dispute :: "'a"
  assumes "quarrels dispute"
    "\<forall> a. quarrels a \<longrightarrow> discord a"
    "\<forall> a. discord a \<longrightarrow> opposesCharity a"
  shows "opposesCharity dispute"
  using assms by blast

lemma the_objection_from_proverbs_transfers_the_opposition_of_anger_to_the_quarrel_it_occasioned:
  fixes fromAnger againstMeekness :: "'a \<Rightarrow> bool"
    and dispute :: "'a"
  assumes "fromAnger dispute"
    "\<forall> a. fromAnger a \<longrightarrow> againstMeekness a"
  shows "againstMeekness dispute"
  using assms by blast

lemma the_argument_from_james_requires_a_specific_sense_of_concupiscence_to_classify_the_quarrel_under_intemperance:
  fixes fromDesire fromIntemperateDesire againstTemperance :: "'a \<Rightarrow> bool"
    and dispute :: "'a"
  assumes "fromDesire dispute"
    "\<forall> a. fromDesire a \<longrightarrow> fromIntemperateDesire a"
    "\<forall> a. fromIntemperateDesire a \<longrightarrow> againstTemperance a"
  shows "againstTemperance dispute"
  using assms by blast

lemma aristotles_opposition_to_affability_is_exemplified_by_contradiction_intended_to_distress:
  fixes aimsToDistress needlessGrief affable :: "'a \<Rightarrow> bool"
    and dispute :: "'a"
  assumes "aimsToDistress dispute"
    "\<forall> a. aimsToDistress a \<longrightarrow> needlessGrief a"
    "\<forall> a. affable a \<longrightarrow> \<not> needlessGrief a"
  shows "\<not> affable dispute"
  by (rule contradicting_to_distress_the_speaker_defeats_affable_conversation[where aimsToDistress=aimsToDistress and needlessGrief=needlessGrief]) (use assms in auto)+

lemma contradicting_because_of_discord_and_contradicting_to_grieve_another_differ_in_the_explanatory_condition:
  fixes contradicts fromDiscord aimsAtDistress :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "contradicts act"
    "aimsAtDistress act"
    "\<not> fromDiscord act"
  shows "contradicts act \<and> \<not> (\<forall> a. aimsAtDistress a \<longrightarrow> fromDiscord a)"
  using assms by blast

lemma one_act_type_can_have_different_causes_so_anger_is_not_necessary_for_a_quarrel:
  fixes quarrel fromAnger :: "'a \<Rightarrow> bool"
    and angry other :: "'a"
  assumes "quarrel angry \<and> fromAnger angry"
    "quarrel other \<and> \<not> fromAnger other"
  shows "(\<exists> a. quarrel a \<and> fromAnger a) \<and> \<not> (\<forall> a. quarrel a \<longrightarrow> fromAnger a)"
  using assms by blast

lemma a_general_origin_in_disordered_desire_leaves_open_the_specific_kind_of_a_vice:
  fixes fromDesire :: "'a \<Rightarrow> bool"
    and kind :: "'a \<Rightarrow> 'k"
    and first second :: "'a"
  assumes "fromDesire first"
    "fromDesire second"
    "kind first \<noteq> kind second"
  shows "\<not> (\<forall> a b. fromDesire a \<longrightarrow> fromDesire b \<longrightarrow> kind a = kind b)"
  using assms by blast

lemma ranking_flattery_by_the_harm_described_in_isaiah_requires_a_comparison_with_the_harm_of_quarrelling:
  fixes harm gravity :: "'a \<Rightarrow> nat"
    and flattery quarrel :: "'a"
  assumes "harm quarrel < harm flattery"
    "\<forall> a b. harm a < harm b \<longrightarrow> gravity a < gravity b"
  shows "gravity quarrel < gravity flattery"
  using assms by blast

lemma an_argument_from_the_disgrace_of_duplicity_to_gravity_requires_the_two_measures_to_agree:
  fixes disgrace gravity :: "'a \<Rightarrow> nat"
    and flattery quarrel :: "'a"
  assumes "disgrace quarrel < disgrace flattery"
    "\<forall> a b. disgrace a < disgrace b \<longrightarrow> gravity a < gravity b"
  shows "gravity quarrel < gravity flattery"
  using assms by blast

lemma the_earlier_argument_from_felt_shame_requires_the_same_ranking_assumption_in_the_comparison_of_social_faults:
  fixes shame gravity :: "'a \<Rightarrow> nat"
    and flattery quarrel :: "'a"
  assumes "shame quarrel < shame flattery"
    "\<forall> a b. shame a < shame b \<longrightarrow> gravity a < gravity b"
  shows "gravity quarrel < gravity flattery"
  by (rule the_objection_from_shame_needs_shame_to_rank_actions_in_the_same_order_as_moral_gravity[where shame=shame]) (use assms in auto)+

lemma the_contrary_reads_the_pastoral_epistles_as_evidence_concerning_quarrels_and_spiritual_office:
  fixes lessCompatibleWithOffice graver :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and quarrel flattery :: "'a"
  assumes "lessCompatibleWithOffice quarrel flattery"
    "\<forall> a b. lessCompatibleWithOffice a b \<longrightarrow> graver a b"
  shows "graver quarrel flattery"
  using assms by blast

lemma the_earlier_comparison_of_equal_property_loss_with_an_added_personal_injury_preserves_its_order_under_a_common_base:
  fixes common lesser greater :: nat
  assumes "lesser < greater"
  shows "common + lesser < common + greater"
  by (rule when_the_added_personal_injury_outweighs_fraud_a_common_property_loss_preserves_that_comparison[OF assms])

lemma a_reversal_between_disgrace_and_gravity_refutes_an_unqualified_comparison_by_disgrace:
  fixes disgrace gravity :: "'a \<Rightarrow> nat"
    and flattery quarrel :: "'a"
  assumes "disgrace quarrel < disgrace flattery"
    "gravity flattery < gravity quarrel"
  shows "\<not> (\<forall> a b. disgrace a < disgrace b \<longrightarrow> gravity a < gravity b)"
  by (rule social_admiration_can_reverse_the_order_of_felt_shame_relative_to_moral_gravity[where one=quarrel and other=flattery]) (use assms in auto)+

lemma felt_shame_can_track_disgrace_even_where_the_graver_wrong_elicits_less_shame:
  fixes shame disgrace gravity :: "'a \<Rightarrow> nat"
    and flattery quarrel :: "'a"
  assumes "\<forall> a. shame a = disgrace a"
    "disgrace quarrel < disgrace flattery"
    "gravity flattery < gravity quarrel"
  shows "shame quarrel < shame flattery \<and> gravity flattery < gravity quarrel"
  using assms by simp

end
