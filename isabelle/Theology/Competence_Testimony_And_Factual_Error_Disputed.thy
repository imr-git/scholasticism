theory Competence_Testimony_And_Factual_Error_Disputed
  imports Witnessing_Confidence_And_The_Measure_Of_Evidence_Disputed
begin

lemma the_objection_from_personal_guilt_treats_every_exclusion_of_evidence_as_a_penalty:
  fixes excluded punitive guilt :: "'c \<Rightarrow> bool"
    and matter :: "'c"
  assumes "excluded matter"
    "\<forall> c. excluded c \<longrightarrow> punitive c"
    "\<forall> c. punitive c \<longrightarrow> guilt c"
  shows "guilt matter"
  using assms by blast

lemma presuming_a_persons_good_intention_does_not_guarantee_the_accuracy_of_every_report:
  fixes sincere accurate :: "'p \<Rightarrow> bool"
    and mistakenWitness :: "'p"
  assumes "sincere mistakenWitness"
    "\<not> accurate mistakenWitness"
  shows "\<not> (\<forall> p. sincere p \<longrightarrow> accurate p)"
  using assms by blast

lemma the_salvation_objection_supposes_that_every_person_has_the_same_duty_to_speak_in_every_case:
  fixes owesWitness eligible guilty :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "owesWitness person"
    "\<not> eligible person"
    "\<forall> p. owesWitness p \<longrightarrow> \<not> eligible p \<longrightarrow> guilty p"
  shows "guilty person"
  using assms by blast

lemma the_citation_attributed_to_gregory_reports_a_medieval_exclusion_based_on_a_household_relation:
  fixes excludedByCitedRule personalGuiltEstablished :: "'p \<Rightarrow> bool"
    and historicalParty :: "'p"
  assumes "excludedByCitedRule historicalParty"
    "\<not> personalGuiltEstablished historicalParty"
  shows "\<not> (\<forall> p. excludedByCitedRule p \<longrightarrow> personalGuiltEstablished p)"
  using assms by blast

lemma a_case_specific_limit_on_reliability_and_a_punitive_finding_of_guilt_are_separate_judgments:
  fixes reliableInMatter guilty admittedOnGroundOfReliability :: "'p \<Rightarrow> bool"
    and witness :: "'p"
  assumes "\<not> reliableInMatter witness"
    "\<not> guilty witness"
    "\<forall> p. admittedOnGroundOfReliability p \<longrightarrow> reliableInMatter p"
  shows "\<not> admittedOnGroundOfReliability witness \<and> \<not> guilty witness"
  using assms by (rule a_limit_on_testimonial_competence_need_not_allege_personal_guilt)

lemma prudential_examination_of_a_report_can_protect_a_third_party_without_attributing_personal_guilt:
  fixes riskToOther requiresChecking guiltEstablished :: "'c \<Rightarrow> bool"
    and report :: "'c"
  assumes "riskToOther report"
    "\<forall> c. riskToOther c \<longrightarrow> requiresChecking c"
    "\<not> guiltEstablished report"
  shows "requiresChecking report \<and> \<not> guiltEstablished report"
  using assms by blast

lemma the_duty_to_testify_in_a_particular_proceeding_presupposes_suitability_and_proper_order:
  fixes suitable properOrder obligedHere :: "'c \<Rightarrow> bool"
    and matter :: "'c"
  assumes "\<forall> c. obligedHere c \<longrightarrow> suitable c \<and> properOrder c"
    "\<not> suitable matter \<or> \<not> properOrder matter"
  shows "\<not> obligedHere matter"
  using assms by blast

lemma factual_falsehood_and_a_deliberate_decision_to_testify_falsely_can_come_apart:
  fixes factuallyFalse intentionalFalsehood :: "'a \<Rightarrow> bool"
    and mistakenReport :: "'a"
  assumes "factuallyFalse mistakenReport"
    "\<not> intentionalFalsehood mistakenReport"
  shows "\<not> (\<forall> a. factuallyFalse a \<longrightarrow> intentionalFalsehood a)"
  using assms by blast

lemma the_officious_lie_objection_depends_on_the_absence_of_injury_and_on_which_ground_of_fault_is_assessed:
  fixes helps harmsAnother mortalFromThisGround :: "'a \<Rightarrow> bool"
    and statement :: "'a"
  assumes "helps statement"
    "\<not> harmsAnother statement"
    "\<forall> a. helps a \<longrightarrow> \<not> harmsAnother a \<longrightarrow> \<not> mortalFromThisGround a"
  shows "\<not> mortalFromThisGround statement"
  using assms by blast

lemma the_objection_from_the_oath_supposes_that_deterrence_adds_nothing_if_another_ground_of_fault_already_exists:
  fixes independentFault oathUseful :: "'a \<Rightarrow> bool"
    and deposition :: "'a"
  assumes "oathUseful deposition"
    "\<forall> a. independentFault a \<longrightarrow> \<not> oathUseful a"
  shows "\<not> independentFault deposition"
  using assms by blast

lemma proverbs_nineteen_supplies_a_warning_about_accountability_for_the_false_witness:
  fixes falseWitness accountable :: "'p \<Rightarrow> bool"
    and witness :: "'p"
  assumes "falseWitness witness"
    "\<forall> p. falseWitness p \<longrightarrow> accountable p"
  shows "accountable witness"
  using assms by blast

lemma a_witness_who_mistakes_a_carefully_reviewed_memory_for_certainty_can_say_something_false_without_intending_false_testimony:
  fixes supposedCertain afterDueCare materiallyFalse knowinglyFalse :: "'a \<Rightarrow> bool"
    and report :: "'a"
  assumes "supposedCertain report"
    "afterDueCare report"
    "materiallyFalse report"
    "\<forall> a. supposedCertain a \<longrightarrow> afterDueCare a \<longrightarrow> \<not> knowinglyFalse a"
  shows "materiallyFalse report \<and> \<not> knowinglyFalse report"
  using assms by blast

lemma absence_of_a_judicial_deprivation_does_not_remove_the_distinct_ground_of_a_violated_oath:
  fixes deprivesOfDue violatedOath perjury :: "'a \<Rightarrow> bool"
    and statement :: "'a"
  assumes "\<not> deprivesOfDue statement"
    "violatedOath statement"
    "\<forall> a. violatedOath a \<longrightarrow> perjury a"
  shows "perjury statement \<and> \<not> deprivesOfDue statement"
  using assms by blast

lemma fear_of_perjury_can_add_a_motive_to_truthfulness_where_the_duty_to_a_neighbor_already_applies:
  fixes motiveToRespectNeighbor fearsPerjury hasAdditionalMotive :: "'p \<Rightarrow> bool"
    and witness :: "'p"
  assumes "motiveToRespectNeighbor witness"
    "fearsPerjury witness"
    "\<forall> p. fearsPerjury p \<longrightarrow> hasAdditionalMotive p"
  shows "motiveToRespectNeighbor witness \<and> hasAdditionalMotive witness"
  using assms by blast

end
