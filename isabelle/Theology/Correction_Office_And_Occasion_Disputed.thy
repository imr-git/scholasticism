theory Correction_Office_And_Occasion_Disputed
  imports Claims_Stewardship_And_Distribution_Disputed Charity_And_Correction
begin

lemma the_gloss_on_zeal_for_justice_excludes_charity_only_if_the_two_attributions_are_exclusive:
  fixes actOf :: "'a \<Rightarrow> 'h \<Rightarrow> bool"
    and admonition :: "'a"
    and justice charity :: "'h"
  assumes "actOf admonition justice"
    "justice \<noteq> charity"
    "\<forall> a h k. actOf a h \<longrightarrow> actOf a k \<longrightarrow> h = k"
  shows "\<not> actOf admonition charity"
  using assms by blast

lemma the_deliberative_role_of_prudence_places_private_advice_with_prudence_under_the_objectors_description:
  fixes privateAdvice counsel directedByPrudence :: "'a \<Rightarrow> bool"
    and correction :: "'a"
  assumes "privateAdvice correction"
    "\<forall> a. privateAdvice a \<longrightarrow> counsel a"
    "\<forall> a. counsel a \<longrightarrow> directedByPrudence a"
  shows "directedByPrudence correction"
  using assms by blast

lemma the_objection_from_bearing_burdens_needs_correction_and_forbearance_to_be_contrary_in_the_same_respect:
  fixes charitable :: "'a \<Rightarrow> bool"
    and opposed :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and correction forbearance :: "'a"
  assumes "charitable forbearance"
    "opposed correction forbearance"
    "\<forall> a b. opposed a b \<longrightarrow> charitable b \<longrightarrow> \<not> charitable a"
  shows "\<not> charitable correction"
  using assms by blast

lemma fraternal_correction_as_a_spiritual_work_of_mercy_is_attributable_to_charity_through_the_motive_of_mercy:
  fixes movedBy :: "'a \<Rightarrow> 'h \<Rightarrow> bool"
    and springsFrom :: "'h \<Rightarrow> 'h \<Rightarrow> bool"
    and correction :: "'a"
    and mercy charity :: "'h"
  assumes "movedBy correction mercy"
    "springsFrom mercy charity"
    "\<forall> a h k. movedBy a h \<longrightarrow> springsFrom h k \<longrightarrow> movedBy a k"
  shows "movedBy correction charity"
  using assms by (rule mercy_mediates_the_reference_of_almsgiving_to_charity)

lemma the_justice_addressing_a_common_injury_and_the_charity_seeking_personal_amendment_have_distinct_immediate_ends:
  fixes endOf :: "'a \<Rightarrow> 'g"
    and fraternal judicial :: "'a"
    and amendment commonRight :: "'g"
  assumes "endOf fraternal = amendment"
    "endOf judicial = commonRight"
    "amendment \<noteq> commonRight"
  shows "fraternal \<noteq> judicial"
  using assms by (rule correcting_for_the_persons_good_and_for_the_community_have_different_ends)

lemma charitys_end_and_prudences_direction_of_means_can_apply_to_one_admonition:
  fixes seeksAmendment wellAdvised directedByPrudence commandedByCharity :: "'a \<Rightarrow> bool"
    and warning :: "'a"
  assumes "seeksAmendment warning"
    "wellAdvised warning"
    "\<forall> a. seeksAmendment a \<longrightarrow> commandedByCharity a"
    "\<forall> a. wellAdvised a \<longrightarrow> directedByPrudence a"
  shows "commandedByCharity warning \<and> directedByPrudence warning"
  using assms by blast

lemma bearing_with_a_person_can_preserve_the_goodwill_that_leads_one_to_seek_their_amendment:
  fixes bearsWith keepsGoodwill seeksAmendment :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and one other :: "'p"
  assumes "bearsWith one other"
    "\<forall> p q. bearsWith p q \<longrightarrow> keepsGoodwill p q"
    "\<forall> p q. keepsGoodwill p q \<longrightarrow> seeksAmendment p q"
  shows "keepsGoodwill one other \<and> seeksAmendment one other"
  using assms by blast

lemma the_objection_from_an_uncorrectable_person_requires_the_command_to_guarantee_the_persons_amendment:
  fixes canBringToAmendment mustCorrect :: "'p \<Rightarrow> bool"
    and recipient :: "'p"
  assumes "\<not> canBringToAmendment recipient"
    "\<forall> p. mustCorrect p \<longrightarrow> canBringToAmendment p"
  shows "\<not> mustCorrect recipient"
  using assms by blast

lemma absence_of_an_express_mention_of_correction_is_conclusive_only_if_decalogue_membership_must_be_literal:
  fixes explicitlyListed underPrecept :: "'a \<Rightarrow> bool"
    and correction :: "'a"
  assumes "\<not> explicitlyListed correction"
    "\<forall> a. underPrecept a \<longrightarrow> explicitlyListed a"
  shows "\<not> underPrecept correction"
  using assms by (rule absence_of_an_explicit_alms_clause_in_the_decalogue_excludes_a_precept_only_on_a_literal_membership_test)

lemma a_holy_persons_omission_challenges_only_a_rule_that_makes_every_omission_grave:
  fixes omits graveFault :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "omits person"
    "\<not> graveFault person"
  shows "\<not> (\<forall> p. omits p \<longrightarrow> graveFault p)"
  using assms by blast

lemma the_objection_from_debt_needs_an_unqualified_duty_to_seek_every_person_to_whom_assistance_might_be_due:
  fixes needsHelp reachable :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "needsHelp person"
    "\<not> reachable person"
  shows "\<not> (\<forall> p. needsHelp p \<longrightarrow> reachable p)"
  using assms by blast

lemma augustines_comparison_of_negligent_omission_presupposes_an_obligation_in_the_case_it_concerns:
  fixes culpableOmission preceptApplies :: "'s \<Rightarrow> bool"
    and occasion :: "'s"
  assumes "culpableOmission occasion"
    "\<forall> s. culpableOmission s \<longrightarrow> preceptApplies s"
  shows "\<exists> s. preceptApplies s"
  using assms by blast

lemma a_duty_to_offer_help_can_extend_to_a_person_whose_ultimate_outcome_the_adviser_does_not_know:
  fixes mayOfferHelp knownToAmend :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "mayOfferHelp person"
    "\<not> knownToAmend person"
  shows "\<not> (\<forall> p. mayOfferHelp p \<longrightarrow> knownToAmend p)"
  using assms by blast

lemma fraternal_assistance_can_fall_under_the_decalogue_through_the_broader_precept_of_piety:
  fixes expresses :: "'a \<Rightarrow> 'k \<Rightarrow> bool"
    and coveredByDecalogue :: "'k \<Rightarrow> bool"
    and correction :: "'a"
    and piety :: "'k"
  assumes "expresses correction piety"
    "coveredByDecalogue piety"
  shows "\<exists> k. expresses correction k \<and> coveredByDecalogue k"
  using assms by (rule the_appeal_to_piety_in_first_timothy_connects_alms_to_the_decalogue_by_an_including_precept)

datatype correction_delay = WaitForHelpfulOccasion | PreferFear | HesitateWithCharity
datatype omission_judgment = MeritoriousOmission | GraveOmission | VenialOmission
fun assess_delay :: "correction_delay \<Rightarrow> omission_judgment" where
  "assess_delay WaitForHelpfulOccasion = MeritoriousOmission" |
  "assess_delay PreferFear = GraveOmission" |
  "assess_delay HesitateWithCharity = VenialOmission"

lemma three_reasons_for_omitting_correction_give_three_distinct_evaluations_in_augustines_case:
  "(\<forall>r. assess_delay r = GraveOmission \<longleftrightarrow> r = PreferFear) \<and>
   (\<forall>r. assess_delay r = VenialOmission \<longleftrightarrow> r = HesitateWithCharity) \<and>
   (\<forall>r. assess_delay r = MeritoriousOmission \<longleftrightarrow> r = WaitForHelpfulOccasion)"
proof -
  have grave: "\<And>r. assess_delay r = GraveOmission \<longleftrightarrow> r = PreferFear"
    by (case_tac r) simp_all
  have slight: "\<And>r. assess_delay r = VenialOmission \<longleftrightarrow> r = HesitateWithCharity"
    by (case_tac r) simp_all
  have good: "\<And>r. assess_delay r = MeritoriousOmission \<longleftrightarrow> r = WaitForHelpfulOccasion"
    by (case_tac r) simp_all
  show ?thesis by (simp only: grave slight good; simp)
qed

lemma the_duty_to_seek_a_specific_charge_and_the_duty_to_help_those_encountered_have_different_domains:
  fixes entrusted encountered mustSeek mustAssist :: "'p \<Rightarrow> bool"
    and one other :: "'p"
  assumes "entrusted one"
    "encountered other"
    "\<forall> p. entrusted p \<longrightarrow> mustSeek p"
    "\<forall> p. encountered p \<longrightarrow> mustAssist p"
  shows "mustSeek one \<and> mustAssist other"
  using assms by blast

lemma jeromes_address_to_priests_limits_fraternal_correction_to_them_only_on_an_exclusivity_reading:
  fixes addressed priest mustAdmonish :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. mustAdmonish p \<longrightarrow> addressed p"
    "\<forall> p. addressed p \<longrightarrow> priest p"
  shows "\<forall> p. mustAdmonish p \<longrightarrow> priest p"
  using assms by blast

lemma the_analogy_of_riches_with_spiritual_superiority_identifies_competence_with_office_in_the_objection:
  fixes givesCorrection spirituallyEquipped holdsOffice :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. givesCorrection p \<longrightarrow> spirituallyEquipped p"
    "\<forall> p. spirituallyEquipped p \<longrightarrow> holdsOffice p"
  shows "\<forall> p. givesCorrection p \<longrightarrow> holdsOffice p"
  using assms by blast

lemma the_analogy_from_natural_motion_requires_the_one_who_helps_to_be_superior_without_qualification:
  fixes admonishes movesToGood superior :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "\<forall> p q. admonishes p q \<longrightarrow> movesToGood p q"
    "\<forall> p q. movesToGood p q \<longrightarrow> superior p q"
  shows "\<forall> p q. admonishes p q \<longrightarrow> superior p q"
  using assms by blast

lemma the_canonical_exhortation_includes_a_lay_believer_in_the_duty_of_fraternal_care:
  fixes office helpsFraternally :: "'p \<Rightarrow> bool"
    and layBeliever :: "'p"
  assumes "\<not> office layBeliever"
    "helpsFraternally layBeliever"
  shows "\<not> (\<forall> p. helpsFraternally p \<longrightarrow> office p)"
  using assms by (rule seeking_a_neighbors_good_can_extend_beyond_holders_of_office)

lemma a_heightened_pastoral_responsibility_can_coexist_with_a_general_duty_of_care:
  fixes faithful office generalDuty greaterResponsibility :: "'p \<Rightarrow> bool"
    and prelate layperson :: "'p"
  assumes "faithful layperson \<and> office prelate"
    "\<not> office layperson"
    "\<forall> p. faithful p \<longrightarrow> generalDuty p"
    "\<forall> p. office p \<longrightarrow> greaterResponsibility p"
  shows "greaterResponsibility prelate \<and> (\<exists> p. generalDuty p \<and> \<not> office p)"
  using assms by blast

lemma the_possession_of_sound_judgment_supplies_the_relevant_capacity_to_help_in_a_particular_case:
  fixes soundIn canAssistIn :: "'p \<Rightarrow> 'm \<Rightarrow> bool"
    and person :: "'p"
    and matter :: "'m"
  assumes "soundIn person matter"
    "\<forall> p m. soundIn p m \<longrightarrow> canAssistIn p m"
  shows "\<exists> m. soundIn person m \<and> canAssistIn person m"
  using assms by blast

lemma two_people_can_each_have_a_capacity_the_other_lacks_under_different_respects:
  fixes competent :: "'p \<Rightarrow> 'm \<Rightarrow> bool"
    and one other :: "'p"
    and first second :: "'m"
  assumes "competent one first \<and> \<not> competent other first"
    "competent other second \<and> \<not> competent one second"
  shows "\<not> (\<forall> m. competent one m \<longrightarrow> competent other m) \<and> \<not> (\<forall> m. competent other m \<longrightarrow> competent one m)"
  using assms by blast

end
