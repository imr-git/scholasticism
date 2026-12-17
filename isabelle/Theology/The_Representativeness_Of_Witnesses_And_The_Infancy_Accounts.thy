theory The_Representativeness_Of_Witnesses_And_The_Infancy_Accounts
  imports The_Two_Advents_And_The_Extent_Of_The_First_Witness
begin

lemma an_order_of_priority_in_proclamation_excludes_an_early_gentile_witness_only_if_priority_is_treated_as_an_absolute_embargo:
  fixes magus :: "'p"
    and gentile earlyWitness :: "'p \<Rightarrow> bool"
  assumes "gentile magus"
    "\<forall> p. gentile p \<longrightarrow> \<not> earlyWitness p"
  shows "\<not> earlyWitness magus"
  using assms by blast

lemma the_earlier_arrival_of_the_shepherds_preserves_priority_while_the_later_arrival_of_the_magi_preserves_inclusion:
  fixes shepherd magus :: "'p"
    and arrives :: "'p \<Rightarrow> nat"
    and israeli gentile :: "'p \<Rightarrow> bool"
  assumes "israeli shepherd \<and> gentile magus"
    "arrives shepherd < arrives magus"
  shows "(\<exists> p q. israeli p \<and> gentile q \<and> arrives p < arrives q) \<and> shepherd \<noteq> magus"
  using assms by auto

lemma the_prohibition_on_consulting_magicians_would_disqualify_the_gospel_magi_only_after_identifying_their_practice_and_restricting_disclosure_to_friends:
  fixes magus :: "'p"
    and condemnedPractice friend chosen :: "'p \<Rightarrow> bool"
  assumes "condemnedPractice magus"
    "\<forall> p. condemnedPractice p \<longrightarrow> \<not> friend p"
    "\<forall> p. chosen p \<longrightarrow> friend p"
  shows "\<not> chosen magus"
  using assms by blast

lemma an_invitation_addressed_to_sinners_cannot_be_restricted_to_persons_already_righteous:
  fixes magus :: "'p"
    and called righteous :: "'p \<Rightarrow> bool"
  assumes "called magus"
    "\<not> righteous magus"
  shows "(\<exists> p. called p \<and> \<not> righteous p) \<and> \<not> (\<forall> p. called p \<longrightarrow> righteous p)"
  using assms by blast

lemma a_worldwide_purpose_would_require_witnesses_from_every_region_only_if_each_region_must_have_its_own_immediate_representative:
  fixes intendedFor directlyWitnesses :: "'r \<Rightarrow> bool"
  assumes "\<forall> r. intendedFor r"
    "\<forall> r. intendedFor r \<longrightarrow> directlyWitnesses r"
  shows "\<forall> r. directlyWitnesses r"
  using assms by blast

lemma a_location_east_of_judea_does_not_by_that_description_have_to_be_the_farthest_eastern_location:
  fixes near far :: "'r"
    and eastOfJudea distant :: "'r \<Rightarrow> bool"
  assumes "eastOfJudea near \<and> \<not> distant near"
    "eastOfJudea far \<and> distant far"
  shows "(\<exists> r. eastOfJudea r \<and> distant r) \<and> \<not> (\<forall> r. eastOfJudea r \<longrightarrow> distant r)"
  using assms by blast

lemma ministering_a_figure_would_require_first_witness_of_its_fulfillment_only_with_a_transfer_from_ritual_office_to_initial_disclosure:
  fixes priest :: "'p"
    and ministersFigure firstWitness :: "'p \<Rightarrow> bool"
  assumes "ministersFigure priest"
    "\<forall> p. ministersFigure p \<longrightarrow> firstWitness p"
  shows "firstWitness priest"
  using assms by blast

lemma pastoral_sincerity_can_supply_a_reason_for_selecting_a_witness_apart_from_holding_a_priestly_office:
  fixes shepherd :: "'p"
    and sincere priest fitWitness :: "'p \<Rightarrow> bool"
  assumes "sincere shepherd"
    "\<not> priest shepherd"
    "\<forall> p. sincere p \<longrightarrow> fitWitness p"
  shows "fitWitness shepherd \<and> \<not> (\<forall> p. fitWitness p \<longrightarrow> priest p)"
  using assms by blast

lemma a_rule_choosing_witnesses_by_likeness_of_age_would_prefer_young_witnesses_to_simeon_and_anna:
  fixes elder :: "'p"
    and resemblesAge fitWitness :: "'p \<Rightarrow> bool"
  assumes "\<not> resemblesAge elder"
    "\<forall> p. fitWitness p \<longrightarrow> resemblesAge p"
  shows "\<not> fitWitness elder"
  using assms by blast

lemma the_righteousness_of_simeon_and_anna_can_ground_credible_testimony_despite_their_difference_in_age_from_the_child:
  fixes elder child :: "'p"
    and just credible :: "'p \<Rightarrow> bool"
    and sameAge :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "just elder"
    "\<forall> p. just p \<longrightarrow> credible p"
    "\<not> sameAge elder child"
  shows "credible elder \<and> \<not> (\<forall> p. credible p \<longrightarrow> sameAge p child)"
  using assms by blast

lemma the_known_election_of_these_witnesses_is_assessed_under_the_premise_that_divine_wisdom_orders_its_acts_fittingly:
  fixes selected wiselyChosen fitting :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. selected p \<longrightarrow> wiselyChosen p"
    "\<forall> p. wiselyChosen p \<longrightarrow> fitting p"
  shows "\<forall> p. selected p \<longrightarrow> fitting p"
  using assms by blast

lemma the_presence_of_witnesses_from_distinct_groups_does_not_entail_that_all_members_of_each_group_witnessed_the_nativity:
  fixes shepherd magus anna absent :: "'p"
    and israelite gentile woman saw :: "'p \<Rightarrow> bool"
  assumes "israelite shepherd \<and> saw shepherd"
    "gentile magus \<and> saw magus"
    "woman anna \<and> saw anna"
    "\<not> saw absent"
  shows "((\<exists> p. israelite p \<and> saw p) \<and> (\<exists> p. gentile p \<and> saw p)) \<and> (\<exists> p. woman p \<and> saw p) \<and> \<not> (\<forall> p. saw p)"
proof -
  have peoples: "(\<exists>p. israelite p \<and> saw p) \<and> (\<exists>p. gentile p \<and> saw p)" by (rule representatives_of_distinct_groups_can_foreshadow_a_universal_scope[where shepherd=shepherd and magus=magus and israelite=israelite and gentile=gentile and witnessed=saw, OF assms(1,2)])
  from peoples assms(3,4) show ?thesis by blast
qed

lemma the_superiority_of_a_direct_cause_would_require_direct_self_manifestation_first_only_if_its_priority_in_value_always_decided_the_order_of_use:
  fixes direct mediated :: "'m"
    and preferable :: "'m \<Rightarrow> 'm \<Rightarrow> bool"
    and inUse :: "'m \<Rightarrow> bool"
  assumes "preferable direct mediated"
    "inUse mediated"
    "\<forall> a b. preferable a b \<longrightarrow> inUse b \<longrightarrow> inUse a"
  shows "inUse direct"
  using assms by blast

lemma the_later_perfection_of_self_manifestation_is_compatible_with_an_earlier_phase_of_mediated_manifestation:
  fixes early later :: "'t"
    and mediated personal :: "'t \<Rightarrow> bool"
  assumes "mediated early \<and> \<not> personal early"
    "personal later"
  shows "(mediated early \<and> personal later) \<and> early \<noteq> later"
  using assms by auto

lemma calling_hidden_wisdom_useless_excludes_a_period_of_silence_only_if_its_use_must_be_public_at_each_instant:
  fixes infancy :: "'t"
    and full hidden wasted :: "'t \<Rightarrow> bool"
  assumes "full infancy"
    "\<forall> t. full t \<longrightarrow> \<not> wasted t"
    "\<forall> t. hidden t \<longrightarrow> wasted t"
  shows "\<not> hidden infancy"
  using assms by blast

lemma the_existence_of_an_appropriate_later_disclosure_refutes_the_inference_from_present_silence_to_a_wasted_gift:
  fixes first later :: "'t"
    and publicAt suitable :: "'t \<Rightarrow> bool"
  assumes "\<not> publicAt first"
    "publicAt later \<and> suitable later"
  shows "(\<not> publicAt first \<and> (\<exists> t. suitable t \<and> publicAt t)) \<and> \<not> (\<forall> t. \<not> publicAt t)"
  using assms by blast

lemma a_report_of_childhood_miracles_becomes_evidence_for_self_manifestation_only_with_a_warrant_for_the_report:
  fixes childhood :: "'e"
    and reported works publiclyDisclosed :: "'e \<Rightarrow> bool"
  assumes "reported childhood"
    "\<forall> e. reported e \<longrightarrow> works e"
    "\<forall> e. works e \<longrightarrow> publiclyDisclosed e"
  shows "publiclyDisclosed childhood"
  using assms by blast

lemma treating_cana_as_the_first_of_jesuss_signs_excludes_an_earlier_childhood_sign_under_the_same_description:
  fixes childhood cana :: "'t"
    and earlier :: "'t \<Rightarrow> 't \<Rightarrow> bool"
    and sign :: "'t \<Rightarrow> bool"
  assumes "earlier childhood cana"
    "sign cana \<and> (\<forall> t. earlier t cana \<longrightarrow> \<not> sign t)"
  shows "sign cana \<and> \<not> sign childhood"
  using assms by blast

lemma leos_description_of_an_infant_with_the_ordinary_outward_appearance_of_infancy_supports_the_absence_of_public_self_announcement:
  fixes child :: "'p"
    and infantAppearance publiclyAnnounces :: "'p \<Rightarrow> bool"
  assumes "infantAppearance child"
    "\<forall> p. infantAppearance p \<longrightarrow> \<not> publiclyAnnounces p"
  shows "\<not> publiclyAnnounces child"
  using assms by blast

end
