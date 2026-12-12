theory Witnessing_Confidence_And_The_Measure_Of_Evidence_Disputed
  imports Review_Of_Judgments_And_The_Limits_Of_A_Sentence_Disputed Justice_And_Witnesses
begin

lemma augustines_reading_of_abraham_distinguishes_omission_from_asserting_a_falsehood:
  fixes omitsStatement assertsFalsehood :: "'a \<Rightarrow> bool"
    and silence :: "'a"
  assumes "omitsStatement silence"
    "\<not> assertsFalsehood silence"
  shows "\<not> (\<forall> a. omitsStatement a \<longrightarrow> assertsFalsehood a)"
  using assms by (rule silence_about_a_fact_and_asserting_its_negation_are_distinct)

lemma the_objection_from_proverbs_shows_why_a_duty_to_disclose_every_confidence_is_too_broad:
  fixes confidence owesDisclosure :: "'c \<Rightarrow> bool"
    and entrustedMatter :: "'c"
  assumes "confidence entrustedMatter"
    "\<not> owesDisclosure entrustedMatter"
  shows "\<not> (\<forall> c. confidence c \<longrightarrow> owesDisclosure c)"
  using assms by blast

lemma the_clerical_exception_challenges_an_unqualified_duty_to_testify_in_every_case:
  fixes memberOfClergy :: "'p \<Rightarrow> bool"
    and mustTestify :: "'p \<Rightarrow> 'c \<Rightarrow> bool"
    and minister :: "'p"
    and caseInPoint :: "'c"
  assumes "memberOfClergy minister"
    "\<not> mustTestify minister caseInPoint"
  shows "\<not> (\<forall> p c. memberOfClergy p \<longrightarrow> mustTestify p c)"
  using assms by blast

lemma augustines_contrast_assigns_different_grounds_to_the_wrongful_failure_to_help_and_the_false_witness:
  fixes motive :: "'a \<Rightarrow> 'm"
    and omission falseWitness :: "'a"
    and refusesHelp intendsInjury :: "'m"
  assumes "motive omission = refusesHelp"
    "motive falseWitness = intendsInjury"
    "refusesHelp \<noteq> intendsInjury"
  shows "omission \<noteq> falseWitness"
  using assms by metis

lemma the_genesis_example_is_limited_to_absent_compulsion_and_absent_particular_injury:
  fixes lawfulCompulsion particularHarm augustineCase :: "'c \<Rightarrow> bool"
    and matter :: "'c"
  assumes "augustineCase matter"
    "\<forall> c. augustineCase c \<longrightarrow> \<not> lawfulCompulsion c \<and> \<not> particularHarm c"
  shows "\<not> lawfulCompulsion matter \<and> \<not> particularHarm matter"
  using assms by blast

lemma an_ordinary_promise_of_secrecy_cannot_cancel_a_prior_due_to_someone_in_serious_danger:
  fixes ordinaryConfidence antecedentDuty promiseCancelsDuty :: "'c \<Rightarrow> bool"
    and matter :: "'c"
  assumes "ordinaryConfidence matter"
    "antecedentDuty matter"
    "\<forall> c. antecedentDuty c \<longrightarrow> \<not> promiseCancelsDuty c"
  shows "ordinaryConfidence matter \<and> \<not> promiseCancelsDuty matter"
  using assms by blast

lemma aquinas_applies_his_earlier_account_of_clerical_office_to_the_medieval_testimony_restriction:
  fixes holdsOffice :: "'p \<Rightarrow> bool"
    and incompatibleWithOffice :: "'a \<Rightarrow> bool"
    and permittedInOffice :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
    and minister :: "'p"
    and deed :: "'a"
  assumes "holdsOffice minister"
    "incompatibleWithOffice deed"
    "\<forall> p a. holdsOffice p \<longrightarrow> permittedInOffice p a \<longrightarrow> \<not> incompatibleWithOffice a"
  shows "\<not> permittedInOffice minister deed"
  using assms by (rule a_role_can_exclude_an_act_on_account_of_its_own_office)

lemma the_two_witnesses_against_naboth_supply_a_scriptural_counterexample_to_infallibility:
  fixes pairedTestimony trueAllegation :: "'c \<Rightarrow> bool"
    and naboth :: "'c"
  assumes "pairedTestimony naboth"
    "\<not> trueAllegation naboth"
  shows "\<not> (\<forall> c. pairedTestimony c \<longrightarrow> trueAllegation c)"
  using assms by blast

lemma the_objection_from_discrepancies_needs_complete_agreement_to_be_a_condition_of_testimonial_warrant:
  fixes agreesInEverything warranted :: "'r \<Rightarrow> bool"
    and reports :: "'r"
  assumes "\<not> agreesInEverything reports"
    "\<forall> r. warranted r \<longrightarrow> agreesInEverything r"
  shows "\<not> warranted reports"
  using assms by blast

lemma the_figures_cited_for_four_medieval_clerical_proceedings_all_exceed_the_ordinary_three:
  "(3::nat) < 7 \<and> (7::nat) < 28 \<and> (28::nat) < 44 \<and> (44::nat) < 72" by simp

lemma deuteronomy_provides_a_minimum_number_in_the_rule_cited_by_the_contrary:
  fixes witnesses :: "nat"
  assumes "witnesses = 2 \<or> witnesses = 3"
  shows "1 < witnesses"
  using assms by arith

lemma no_positive_number_of_agreeing_witnesses_logically_guarantees_the_truth_of_their_account:
  fixes n :: nat
  shows "\<exists>(report :: nat \<Rightarrow> bool) (fact :: bool).
    (\<forall>i. i < n + 1 \<longrightarrow> report i = True) \<and> fact = False \<and> report 0 \<noteq> fact"
  by (rule exI[of _ "\<lambda>_. True"], rule exI[of _ False], simp)

fun compatible_times :: "'a option \<Rightarrow> 'a option \<Rightarrow> bool" where
  "compatible_times (Some x) (Some y) = (x = y)"
| "compatible_times None q = True"
| "compatible_times (Some x) None = True"

lemma failure_to_remember_a_time_differs_from_positively_locating_the_same_event_at_two_conflicting_times:
  "compatible_times None (Some x) \<and> (compatible_times (Some x) (Some y) = (x = y))"
  by simp

lemma a_special_procedural_threshold_for_a_named_historical_office_does_not_determine_the_general_threshold:
  fixes threshold :: "'f \<Rightarrow> nat"
    and ordinary special :: "'f"
  assumes "threshold ordinary = 2"
    "threshold special = 7"
  shows "threshold ordinary \<noteq> threshold special"
  using assms by arith

end
