theory The_Last_Practical_Judgment_And_Its_Authority
  imports Culpable_Ignorance_And_The_Governance_Of_Delight
begin

lemma locating_consent_in_appetite_excludes_rational_attribution_only_if_the_two_attributions_are_mutually_exclusive:
  fixes choice :: "'a"
    and assent appetitive rational :: "'a \<Rightarrow> bool"
  assumes "assent choice"
    "\<forall> a. assent a \<longrightarrow> appetitive a"
    "\<forall> a. appetitive a \<longrightarrow> \<not> rational a"
  shows "\<not> rational choice"
  using assms by blast

lemma a_willing_that_terminates_in_what_reason_has_judged_can_be_attributed_to_both_will_and_reason:
  fixes choice :: "'a"
    and tendsToJudged followsDeliberation ofWill ofReason :: "'a \<Rightarrow> bool"
  assumes "tendsToJudged choice \<and> followsDeliberation choice"
    "\<forall> a. tendsToJudged a \<longrightarrow> ofWill a"
    "\<forall> a. followsDeliberation a \<longrightarrow> ofReason a"
  shows "(ofWill choice \<and> ofReason choice) \<and> \<not> (\<forall> a. ofWill a \<longrightarrow> \<not> ofReason a)"
  using assms by blast

lemma the_absence_of_an_explicit_thought_of_divine_law_would_exclude_higher_reason_only_if_every_consent_under_its_office_required_that_thought:
  fixes decision :: "'a"
    and explicitlyConsiders attributedToHigher :: "'a \<Rightarrow> bool"
  assumes "\<not> explicitlyConsiders decision"
    "\<forall> a. attributedToHigher a \<longrightarrow> explicitlyConsiders a"
  shows "\<not> attributedToHigher decision"
  using assms by blast

lemma active_disregard_after_consideration_and_culpable_omission_of_consideration_can_both_leave_a_deliberate_deed_unrestrained:
  fixes contempt neglect :: "'a"
    and considers letsPass responsible :: "'a \<Rightarrow> bool"
  assumes "considers contempt \<and> letsPass contempt"
    "\<not> considers neglect \<and> letsPass neglect"
    "\<forall> a. letsPass a \<longrightarrow> responsible a"
  shows "(responsible contempt \<and> responsible neglect) \<and> \<not> (\<forall> a. responsible a \<longrightarrow> considers a)"
  using assms by blast

lemma the_lower_offices_judgment_of_delectation_would_transfer_to_the_final_deed_only_if_the_two_were_under_its_jurisdiction_in_the_same_way:
  fixes delight deed :: "'a"
    and subjectToLaw lowerMayFinalize :: "'a \<Rightarrow> bool"
  assumes "subjectToLaw delight \<and> subjectToLaw deed"
    "lowerMayFinalize delight"
    "\<forall> a b. subjectToLaw a \<longrightarrow> subjectToLaw b \<longrightarrow> lowerMayFinalize a \<longrightarrow> lowerMayFinalize b"
  shows "lowerMayFinalize deed"
  using assms by blast

lemma a_delight_first_accepted_under_a_temporal_consideration_can_later_be_assented_to_after_a_higher_rule_has_been_considered:
  fixes preliminary sustained :: "'a"
    and aboutDelight temporal higherConsidered continues higherAssent :: "'a \<Rightarrow> bool"
  assumes "aboutDelight preliminary \<and> temporal preliminary \<and> \<not> higherConsidered preliminary"
    "aboutDelight sustained \<and> higherConsidered sustained \<and> continues sustained"
    "\<forall> a. higherConsidered a \<longrightarrow> continues a \<longrightarrow> higherAssent a"
  shows "(aboutDelight preliminary \<and> aboutDelight sustained \<and> higherAssent sustained) \<and> preliminary \<noteq> sustained"
  using assms by metis

lemma a_sudden_imaginative_movement_can_precede_all_rational_deliberation_but_does_not_yet_exhibit_a_complete_lower_rational_judgment:
  fixes movement :: "'a"
    and causedByImage timeForDeliberation lowerJudgment :: "'a \<Rightarrow> bool"
  assumes "causedByImage movement \<and> \<not> timeForDeliberation movement"
    "\<forall> a. lowerJudgment a \<longrightarrow> timeForDeliberation a"
  shows "causedByImage movement \<and> \<not> lowerJudgment movement"
  using assms by blast

lemma the_time_required_for_lower_deliberation_can_already_give_the_higher_judgment_an_opportunity_to_intervene:
  fixes decision :: "'a"
    and lowerDeliberates timeAvailable canIntervene allows imputable :: "'a \<Rightarrow> bool"
  assumes "lowerDeliberates decision \<and> allows decision"
    "\<forall> a. lowerDeliberates a \<longrightarrow> timeAvailable a"
    "\<forall> a. timeAvailable a \<longrightarrow> canIntervene a"
    "\<forall> a. canIntervene a \<longrightarrow> allows a \<longrightarrow> imputable a"
  shows "canIntervene decision \<and> imputable decision"
  using assms by blast

lemma the_handing_on_of_the_forbidden_fruit_figures_a_decision_for_external_execution_if_the_occasion_arises:
  fixes decision :: "'a"
    and resolvesIfAble occurs higherConsent :: "'a \<Rightarrow> bool"
  assumes "resolvesIfAble decision \<and> \<not> occurs decision"
    "\<forall> a. resolvesIfAble a \<longrightarrow> higherConsent a"
  shows "(higherConsent decision \<and> \<not> occurs decision) \<and> \<not> (\<forall> a. higherConsent a \<longrightarrow> occurs a)"
  using assms by blast

lemma the_last_practical_consent_belongs_to_the_judgment_of_the_higher_rule_even_though_the_lower_office_can_judge_a_precursor:
  fixes deed delight :: "'a"
    and consent last higher lower :: "'a \<Rightarrow> bool"
  assumes "consent deed"
    "\<forall> a. consent a \<longrightarrow> last a"
    "\<forall> a. last a \<longrightarrow> higher a"
    "lower delight"
    "\<forall> a. lower a \<longrightarrow> higher a"
  shows "higher deed \<and> (lower delight \<and> higher delight)"
proof -
  note r = final_consent_calls_on_the_higher_rule[where finalConsent=consent and lastJudgment=last and higherReason=higher and a=deed, OF assms(1-3)]
  from r assms(4,5) show ?thesis by blast
qed

end
