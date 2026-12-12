theory The_Promise_To_Zion_And_The_Speaker_In_The_Pride_Objection_Disputed
  imports Benedicts_Twelve_Degrees_Their_Reversal_And_The_Different_Measures_Of_Humility_Disputed
begin

lemma the_isaian_promise_would_exclude_fault_only_on_a_common_referent_of_the_promised_and_disordered_good:
  fixes promised divineWork sinful :: "'g \<Rightarrow> bool"
    and zionGood desire :: "'g"
  assumes "promised zionGood"
    "\<forall> g. promised g \<longrightarrow> divineWork g"
    "\<forall> g. divineWork g \<longrightarrow> \<not> sinful g"
  shows "(\<not> sinful zionGood) \<and> (desire = zionGood \<longrightarrow> \<not> sinful desire)"
  using assms by blast

lemma pursuing_a_likeness_to_god_under_some_description_does_not_make_each_mode_of_seeking_excellence_proportionate:
  fixes seeksLikeness exceedsDue proportional ordered :: "'a \<Rightarrow> bool"
    and desire :: "'a"
  assumes "seeksLikeness desire"
    "exceedsDue desire"
    "\<forall> a. exceedsDue a \<longrightarrow> \<not> proportional a"
    "\<forall> a. ordered a \<longrightarrow> proportional a"
  shows "\<exists> a. seeksLikeness a \<and> \<not> ordered a"
proof -
 have "\<not> ordered desire" by (rule aspiration_above_ones_due_measure_conflicts_with_right_reason[where exceedsDueExcellence=exceedsDue and proportionate=proportional, OF assms(2-4)])
 with assms(1) show ?thesis by blast
qed

lemma the_argument_from_an_absent_opposite_requires_a_complete_search_for_the_relevant_kind_of_deficiency:
  fixes opposes found :: "'v \<Rightarrow> bool"
  assumes "\<forall> v. \<not> found v"
    "\<forall> v. opposes v \<longrightarrow> found v"
  shows "\<not> (\<exists> v. opposes v)"
  using assms by blast

lemma tobits_instruction_about_pride_extends_to_both_inward_thought_and_outward_speech:
  fixes forbiddenToDominate :: "'f \<Rightarrow> bool"
    and thought speech :: "'f"
  assumes "forbiddenToDominate thought"
    "forbiddenToDominate speech"
    "thought \<noteq> speech"
  shows "\<exists> a b. forbiddenToDominate a \<and> forbiddenToDominate b \<and> a \<noteq> b"
  using assms by blast

lemma the_excess_of_goods_promised_to_zion_does_not_entail_an_excess_in_the_recipients_will:
  fixes gives :: "'g \<Rightarrow> bool"
    and canOccasion :: "'g \<Rightarrow> 'a \<Rightarrow> bool"
    and wills :: "'a \<Rightarrow> bool"
    and riches :: "'g"
    and pride :: "'a"
  assumes "gives riches"
    "canOccasion riches pride"
    "\<not> wills pride"
  shows "\<not> (\<forall> g a. gives g \<longrightarrow> canOccasion g a \<longrightarrow> wills a)"
  using assms by blast

lemma natural_hunger_illustrates_how_a_good_object_and_an_excessive_desire_can_coincide:
  fixes naturalObject exceeds proportional reasonable :: "'a \<Rightarrow> bool"
    and appetite :: "'a"
  assumes "naturalObject appetite"
    "exceeds appetite"
    "\<forall> a. exceeds a \<longrightarrow> \<not> proportional a"
    "\<forall> a. reasonable a \<longrightarrow> proportional a"
  shows "\<not> (\<forall> a. naturalObject a \<longrightarrow> reasonable a)"
proof -
 have "\<not> reasonable appetite" by (rule aspiration_above_ones_due_measure_conflicts_with_right_reason[where exceedsDueExcellence=exceeds and proportionate=proportional, OF assms(2-4)])
 with assms(1) show ?thesis by blast
qed

lemma aspiration_at_the_due_level_avoids_both_excess_in_pride_and_the_deficiency_related_to_smallness_of_soul:
  fixes aspiration due :: nat
  assumes "aspiration = due"
  shows "\<not> aspiration < due \<and> \<not> due < aspiration"
  by (rule a_single_rational_measure_can_check_both_overreaching_and_refusal_of_a_due_good[OF assms])

lemma extending_pride_to_every_fault_depends_on_taking_the_universal_claim_as_an_endorsed_premise:
  fixes fault labeledProud inwardContempt :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. fault a \<longrightarrow> labeledProud a"
    "\<forall> a. labeledProud a \<longrightarrow> inwardContempt a"
  shows "\<forall> a. fault a \<longrightarrow> inwardContempt a"
  using assms by blast

lemma the_gloss_on_job_yields_universal_pride_if_transgression_is_always_contempt_inwardly_willed:
  fixes fault breaches proud :: "'a \<Rightarrow> bool"
    and lapse :: "'a"
  assumes "fault lapse"
    "\<forall> a. fault a \<longrightarrow> breaches a"
  shows "breaches lapse \<and> ((\<forall> a. breaches a \<longrightarrow> proud a) \<longrightarrow> proud lapse)"
  using assms by blast

lemma a_fault_can_endanger_every_virtue_in_some_case_without_being_its_direct_contrary_in_every_case:
  fixes canBeMisused directContrary :: "'v \<Rightarrow> bool"
    and other :: "'v"
  assumes "canBeMisused other"
    "\<not> directContrary other"
  shows "\<not> (\<forall> v. canBeMisused v \<longrightarrow> directContrary v)"
  using assms by blast

lemma a_broad_range_of_materials_does_not_preclude_one_formal_ground_for_pride:
  fixes ground :: "'m \<Rightarrow> 'f"
    and gold eloquence :: "'m"
    and excellence :: "'f"
  assumes "gold \<noteq> eloquence"
    "ground gold = excellence"
    "ground eloquence = excellence"
  shows "\<exists> m n. m \<noteq> n \<and> ground m = ground n"
  using assms by metis

lemma augustines_example_of_a_wrong_act_without_pride_excludes_pride_as_the_genus_of_all_wrong_acts:
  fixes fault proud weakness :: "'a \<Rightarrow> bool"
    and lapse :: "'a"
  assumes "fault lapse"
    "weakness lapse"
    "\<forall> a. weakness a \<longrightarrow> \<not> proud a"
  shows "\<not> (\<forall> a. fault a \<longrightarrow> proud a)"
  using assms by blast

lemma quoting_an_adversarys_universal_claim_can_be_distinguished_from_asserting_it_in_ones_own_voice:
  fixes reports :: "'p \<Rightarrow> bool"
    and content :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
    and fault :: "'a \<Rightarrow> bool"
    and dictum :: "'p"
    and lapse :: "'a"
  assumes "reports dictum"
    "fault lapse"
    "\<not> content dictum lapse"
  shows "reports dictum \<and> \<not> (\<forall> a. fault a \<longrightarrow> content dictum a)"
  using assms by blast

lemma an_external_description_of_a_transgression_can_outstrip_what_the_person_intended_under_that_description:
  fixes effects intends :: "'a \<Rightarrow> 'd \<Rightarrow> bool"
    and deed :: "'a"
    and description :: "'d"
  assumes "effects deed description"
    "\<not> intends deed description"
  shows "\<not> (\<forall> a d. effects a d \<longrightarrow> intends a d)"
  using assms by blast

lemma indirect_corruption_by_using_a_virtue_as_an_occasion_does_not_make_pride_its_proper_contrary:
  fixes misused directlyOpposed :: "'v \<Rightarrow> bool"
    and humility other :: "'v"
  assumes "other \<noteq> humility"
    "misused other"
    "\<forall> v. directlyOpposed v \<longrightarrow> v = humility"
  shows "\<exists> v. misused v \<and> \<not> directlyOpposed v"
  using assms by blast

lemma two_materially_different_goods_can_both_be_pursued_as_signs_of_personal_superiority:
  fixes ground :: "'m \<Rightarrow> 'f"
    and wealth skill :: "'m"
    and distinctionOfSelf :: "'f"
  assumes "wealth \<noteq> skill"
    "ground wealth = distinctionOfSelf"
    "ground skill = distinctionOfSelf"
  shows "\<exists> m n. m \<noteq> n \<and> ground m = ground n"
  by (rule a_broad_range_of_materials_does_not_preclude_one_formal_ground_for_pride[where gold=wealth and eloquence=skill and excellence=distinctionOfSelf, OF assms])

end
