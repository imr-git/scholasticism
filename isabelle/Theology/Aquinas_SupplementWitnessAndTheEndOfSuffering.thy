theory Aquinas_SupplementWitnessAndTheEndOfSuffering
  imports Aquinas_SupplementPurposeAndConsent Martyrdom_And_Witness
begin

lemma requiring_supererogation_would_exclude_any_confession_required_in_its_circumstances:
  fixes confession :: "'kind"
    and required beyond crowned :: "'kind \<Rightarrow> bool"
  assumes "required confession"
    "\<forall> k. required k \<longrightarrow> \<not> beyond k"
    "\<forall> k. crowned k \<longrightarrow> beyond k"
  shows "\<not> crowned confession"
  using assms by auto

lemma the_external_origin_of_a_trial_would_exclude_merit_only_if_it_excluded_free_endurance:
  fixes imposed freelyBorne rewarded :: "bool"
  assumes "imposed"
    "imposed \<longrightarrow> \<not> freelyBorne"
    "rewarded \<longrightarrow> freelyBorne"
  shows "\<not> rewarded"
  using assms by auto

lemma bernards_three_cases_distinguish_will_from_the_completed_exterior_event:
  fixes john stephen innocents :: "'person"
    and intends dies :: "'person \<Rightarrow> bool"
  assumes "intends john \<and> \<not> dies john"
    "intends stephen \<and> dies stephen"
    "dies innocents \<and> \<not> intends innocents"
  shows "(\<exists> p. intends p \<and> dies p) \<and> \<not> (\<forall> p. intends p \<longrightarrow> dies p) \<and> \<not> (\<forall> p. dies p \<longrightarrow> intends p)"
  using assms by auto

lemma ranking_every_title_by_subjective_grief_would_transfer_the_mothers_case_to_exterior_suffering:
  fixes outward inward :: "nat"
    and titled :: "nat \<Rightarrow> bool"
  assumes "outward \<le> inward"
    "\<forall> x y. x \<le> y \<longrightarrow> titled x \<longrightarrow> titled y"
    "\<not> titled inward"
  shows "\<not> titled outward"
  using assms by auto

lemma identifying_every_analogical_martyrdom_with_the_technical_kind_would_include_penance:
  fixes penance :: "'kind"
    and calledMartyrdom titled :: "'kind \<Rightarrow> bool"
  assumes "calledMartyrdom penance"
    "\<not> titled penance"
  shows "\<not> (\<forall> k. calledMartyrdom k \<longrightarrow> titled k)"
  using assms by auto

lemma a_commemorated_case_classified_as_unlawful_creates_a_conflict_for_an_unqualified_award_rule:
  fixes reportedCase :: "'kind"
    and commemorated lawful titled :: "'kind \<Rightarrow> bool"
  assumes "commemorated reportedCase \<and> \<not> lawful reportedCase"
    "\<forall> k. titled k \<longrightarrow> lawful k"
  shows "\<not> (\<forall> k. commemorated k \<longrightarrow> titled k)"
  using assms by auto

lemma survival_for_an_interval_poses_an_objection_only_if_it_marks_the_end_of_the_trial:
  fixes survives ceased untilDeath crown :: "bool"
  assumes "survives"
    "survives \<longrightarrow> ceased"
    "ceased \<longrightarrow> \<not> untilDeath"
    "crown \<longrightarrow> untilDeath"
  shows "\<not> crown"
  using assms by auto

lemma a_subjective_preference_for_property_could_transfer_the_reward_only_if_the_rule_tracks_that_preference:
  fixes property body :: "nat"
    and sufficient :: "nat \<Rightarrow> bool"
  assumes "body \<le> property"
    "\<forall> x y. x \<le> y \<longrightarrow> sufficient x \<longrightarrow> sufficient y"
    "\<not> sufficient property"
  shows "\<not> sufficient body"
  using assms by auto

lemma a_comparison_between_virtues_cannot_by_itself_determine_which_act_counts_as_witness:
  fixes faith justice :: "nat"
    and titled :: "nat \<Rightarrow> bool"
  assumes "faith < justice"
    "\<forall> x y. x < y \<longrightarrow> titled x \<longrightarrow> titled y"
    "\<not> titled justice"
  shows "\<not> titled faith"
  using assms by auto

lemma a_common_divine_origin_for_truth_would_be_sufficient_only_if_origin_determined_the_end_of_testimony:
  fixes divineOrigin orderedToChrist sufficient :: "'kind \<Rightarrow> bool"
  assumes "\<forall> k. divineOrigin k"
    "\<forall> k. divineOrigin k \<longrightarrow> orderedToChrist k"
    "\<forall> k. orderedToChrist k \<longrightarrow> sufficient k"
  shows "\<forall> k. sufficient k"
  using assms by auto

lemma transferring_a_title_by_community_of_the_good_requires_one_unchanged_order_of_ends:
  fixes publicGood privateGood :: "nat"
    and crowned :: "nat \<Rightarrow> bool"
  assumes "privateGood < publicGood"
    "\<forall> x y. x < y \<longrightarrow> crowned x \<longrightarrow> crowned y"
    "\<not> crowned publicGood"
  shows "\<not> crowned privateGood"
  using assms by auto

lemma commemoration_in_the_absence_of_free_choice_defeats_a_universal_claim_about_personal_merit:
  fixes child :: "'person"
    and commemorated free merited :: "'person \<Rightarrow> bool"
  assumes "commemorated child \<and> \<not> free child"
    "\<forall> p. merited p \<longrightarrow> free p"
  shows "\<not> (\<forall> p. commemorated p \<longrightarrow> merited p)"
  using assms by auto

lemma augustines_comparison_supports_the_crown_only_with_a_rule_preserving_eligibility_for_it:
  fixes virginity martyrdom :: "nat"
    and eligible :: "nat \<Rightarrow> bool"
  assumes "virginity \<le> martyrdom"
    "eligible virginity"
    "\<forall> x y. x \<le> y \<longrightarrow> eligible x \<longrightarrow> eligible y"
  shows "eligible martyrdom"
  using assms by auto

lemma special_recognition_requires_a_distinctive_kind_of_endurance_in_the_contest_analogy:
  fixes witness :: "'kind"
    and endured exceptional honored :: "'kind \<Rightarrow> bool"
  assumes "endured witness \<and> exceptional witness"
    "\<forall> k. endured k \<longrightarrow> exceptional k \<longrightarrow> honored k"
  shows "honored witness"
  using assms by auto

lemma the_endured_trial_and_its_cause_are_distinct_conditions_of_the_witness:
  fixes witness other :: "'kind"
    and faithful mortal fortitude qualifies :: "'kind \<Rightarrow> bool"
  assumes "faithful witness"
    "mortal witness"
    "\<forall> a. faithful a \<longrightarrow> mortal a \<longrightarrow> fortitude a"
    "mortal other \<and> \<not> faithful other"
    "\<forall> a. qualifies a \<longrightarrow> faithful a"
  shows "fortitude witness \<and> \<not> (\<forall> a. mortal a \<longrightarrow> qualifies a)"
  proof -
   have act: "fortitude witness" using remaining_faithful_under_mortal_persecution_fits_the_proper_matter_of_fortitude[where keepsFaithOrJustice=faithful and enduresMortalDanger=mortal and fortitudeAct=fortitude and witness=witness, OF assms(1-3)] .
   show ?thesis using act assms(4,5) by blast
 qed

lemma a_required_act_can_retain_the_perfection_on_which_its_special_title_depends:
  fixes confession :: "'kind"
    and obligatory excellent crowned :: "'kind \<Rightarrow> bool"
  assumes "obligatory confession \<and> excellent confession"
    "\<forall> k. excellent k \<longrightarrow> crowned k"
  shows "\<exists> k. obligatory k \<and> crowned k"
  using assms by auto

lemma an_imposed_trial_can_express_a_voluntary_fidelity_understood_as_a_sign_of_charity:
  fixes testimony :: "'kind"
    and imposed endured expressesCharity excellentSign :: "'kind \<Rightarrow> bool"
  assumes "imposed testimony"
    "endured testimony"
    "expressesCharity testimony"
    "\<forall> k. expressesCharity k \<longrightarrow> excellentSign k"
  shows "imposed testimony \<and> (\<exists> k. endured k \<and> excellentSign k)"
  using assms(1) the_value_of_martyrdom_as_a_sign_depends_on_the_charity_it_expresses[where enduresDeath=endured and expressesGreatCharity=expressesCharity and excellentAsSign=excellentSign and testimony=testimony, OF assms(2-4)] by blast

lemma a_greater_root_of_charity_and_absence_of_the_completed_trial_can_coexist:
  fixes intending enduring :: "'person"
    and charity :: "'person \<Rightarrow> nat"
    and completed aureole :: "'person \<Rightarrow> bool"
  assumes "charity enduring < charity intending"
    "\<not> completed intending \<and> aureole enduring"
    "\<forall> p. aureole p \<longrightarrow> completed p"
  shows "charity enduring < charity intending \<and> \<not> aureole intending \<and> aureole enduring"
  using assms by auto

lemma the_metaphorical_use_for_marys_grief_need_not_meet_the_technical_bodily_criterion:
  fixes mary :: "'person"
    and calledMartyr bodilyTrial technical :: "'person \<Rightarrow> bool"
  assumes "calledMartyr mary \<and> \<not> bodilyTrial mary"
    "\<forall> p. technical p \<longrightarrow> bodilyTrial p"
  shows "\<exists> p. calledMartyr p \<and> \<not> technical p"
  using assms by auto

lemma greater_duration_of_penance_does_not_imply_greater_intensity_or_the_same_end:
  fixes penance trial :: "'kind"
    and duration intensity :: "'kind \<Rightarrow> nat"
  assumes "duration trial < duration penance"
    "intensity penance < intensity trial"
  shows "\<not> (\<forall> x y. duration x < duration y \<longrightarrow> intensity x < intensity y)"
  using assms by (metis less_asym)

lemma belief_about_one_commemorated_episode_does_not_yield_a_general_permission:
  fixes episode other :: "'kind"
    and reportedException :: "'kind \<Rightarrow> bool"
  assumes "reportedException episode"
    "\<not> reportedException other"
  shows "(\<exists> k. reportedException k) \<and> \<not> (\<forall> k. reportedException k)"
  using assms by auto

lemma the_continuity_of_the_trial_to_death_and_the_immediate_physical_cause_are_independent:
  fixes prisoner released :: "'person"
    and continues directWound crown :: "'person \<Rightarrow> bool"
  assumes "continues prisoner \<and> \<not> directWound prisoner"
    "\<not> continues released"
    "\<forall> p. crown p \<longleftrightarrow> continues p"
  shows "(\<exists> p. crown p \<and> \<not> directWound p) \<and> \<not> crown released"
  using assms by auto

lemma the_loss_of_property_alone_lacks_the_bodily_danger_required_by_the_technical_title:
  fixes dispossessed :: "'person"
    and loss bodilyPeril crown :: "'person \<Rightarrow> bool"
  assumes "loss dispossessed \<and> \<not> bodilyPeril dispossessed"
    "\<forall> p. crown p \<longrightarrow> bodilyPeril p"
  shows "\<exists> p. loss p \<and> \<not> crown p"
  using assms by auto

lemma a_public_work_directed_to_christ_can_bear_witness_in_the_absence_of_a_demand_for_verbal_profession:
  fixes act :: "'kind"
    and standsForVirtue expressesFaith verbalDemand :: "'kind \<Rightarrow> bool"
  assumes "standsForVirtue act"
    "\<forall> k. standsForVirtue k \<longrightarrow> expressesFaith k"
    "\<not> verbalDemand act"
  shows "\<exists> k. expressesFaith k \<and> \<not> verbalDemand k"
  using witness_by_a_just_deed_can_express_faith_without_a_verbal_denial_being_demanded[where standsForJustice=standsForVirtue and expressesFaith=expressesFaith and explicitCreedalDemand=verbalDemand and testimony=act, OF assms] .

lemma a_truth_outside_the_articles_of_faith_can_be_confessed_for_the_same_end_under_an_additional_intention:
  fixes otherTruth :: "'kind"
    and article relatedEnd witnesses :: "'kind \<Rightarrow> bool"
  assumes "\<not> article otherTruth \<and> relatedEnd otherTruth"
    "\<forall> k. relatedEnd k \<longrightarrow> witnesses k"
  shows "\<exists> k. witnesses k \<and> \<not> article k"
  using assms by auto

lemma the_public_character_of_a_created_good_does_not_determine_its_relation_to_the_uncreated_end:
  fixes one two :: "'kind"
    and publicService christEnd title :: "'kind \<Rightarrow> bool"
  assumes "publicService one \<and> publicService two"
    "christEnd one \<and> \<not> christEnd two"
    "\<forall> k. title k \<longleftrightarrow> christEnd k"
  shows "publicService one \<and> publicService two \<and> title one \<and> \<not> title two"
  using assms by auto

lemma the_two_reported_accounts_of_the_innocents_support_either_full_voluntary_merit_or_a_participated_joy:
  fixes free full participated joy :: "bool"
  assumes "free \<or> \<not> free"
    "free \<longrightarrow> full"
    "\<not> free \<longrightarrow> participated"
    "full \<longrightarrow> joy"
    "participated \<longrightarrow> joy"
  shows "(full \<or> participated) \<and> joy"
  using assms by auto

end
