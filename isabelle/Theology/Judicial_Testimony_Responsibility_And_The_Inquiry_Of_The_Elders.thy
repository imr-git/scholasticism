theory Judicial_Testimony_Responsibility_And_The_Inquiry_Of_The_Elders
  imports Witnessing_Confidence_And_The_Measure_Of_Evidence_Disputed Common_Use_Commerce_And_The_Debts_Of_Neighbors
begin

lemma a_single_remote_tribunal_would_burden_ordinary_judgment_if_all_disputes_had_to_be_referred_to_it:
  fixes commonCause :: "'c"
    and needsDecision referred easyAccess :: "'c \<Rightarrow> bool"
  assumes "needsDecision commonCause"
    "\<forall> c. needsDecision c \<longrightarrow> referred c"
    "\<forall> c. referred c \<longrightarrow> \<not> easyAccess c"
  shows "\<not> easyAccess commonCause"
  using assms by blast

lemma the_local_judges_and_the_reference_of_an_exceptionally_difficult_cause_satisfy_different_needs:
  fixes simple disputed :: "'c"
    and locallySettled dividesExperts referred :: "'c \<Rightarrow> bool"
  assumes "locallySettled simple"
    "dividesExperts disputed"
    "\<forall> c. dividesExperts c \<longrightarrow> referred c"
    "\<forall> c. locallySettled c \<longrightarrow> \<not> referred c"
  shows "(locallySettled simple \<and> \<not> referred simple) \<and> referred disputed \<and> simple \<noteq> disputed"
  using assms by metis

lemma the_false_witnesses_against_naboth_and_susanna_disprove_infallibility_even_when_a_procedure_requires_plural_testimony:
  fixes naboth susanna :: "'c"
    and paired trueCharge :: "'c \<Rightarrow> bool"
  assumes "paired naboth"
    "\<not> trueCharge naboth"
    "paired susanna \<and> \<not> trueCharge susanna"
  shows "\<not> (\<forall> c. paired c \<longrightarrow> trueCharge c) \<and> (paired susanna \<and> \<not> trueCharge susanna)"
proof (intro conjI)
  show "\<not> (\<forall>c. paired c \<longrightarrow> trueCharge c)"
    by (rule the_two_witnesses_against_naboth_supply_a_scriptural_counterexample_to_infallibility[where naboth=naboth], use assms(1,2) in auto)
  from assms(3) show "paired susanna" and "\<not> trueCharge susanna" by auto
qed

lemma whether_a_judge_may_accept_a_report_and_whether_the_evidence_entails_its_truth_are_distinct_questions:
  fixes examined deceptive :: "'c"
    and agreement credible admitted trueReport :: "'c \<Rightarrow> bool"
  assumes "agreement examined \<and> credible examined"
    "\<forall> c. agreement c \<longrightarrow> credible c \<longrightarrow> admitted c"
    "agreement deceptive \<and> \<not> trueReport deceptive"
  shows "admitted examined \<and> \<not> (\<forall> c. agreement c \<longrightarrow> trueReport c)"
  using assms by blast

lemma fivefold_and_fourfold_restitution_cannot_both_be_read_from_the_same_offense_measure_under_a_single_invariant_rate:
  fixes ox sheep :: "'c"
    and gravity tariff :: "'c \<Rightarrow> nat"
  assumes "gravity ox = gravity sheep"
    "tariff ox = 5 \<and> tariff sheep = 4"
  shows "\<not> (\<forall> x y. gravity x = gravity y \<longrightarrow> tariff x = tariff y)"
proof -
  have difference: "tariff ox \<noteq> tariff sheep" using assms(2) by auto
  from difference assms(1) show ?thesis by blast
qed

lemma wholly_involuntary_action_and_the_expiation_of_a_factual_mistake_are_distinct_mitigations_in_the_reply:
  fixes compelled mistaken :: "'c"
    and entirelyInvoluntary factualIgnorance judiciallyPunished expiation owedPenalty :: "'c \<Rightarrow> bool"
  assumes "entirelyInvoluntary compelled"
    "factualIgnorance mistaken"
    "\<forall> c. entirelyInvoluntary c \<longrightarrow> \<not> owedPenalty c"
    "\<forall> c. factualIgnorance c \<longrightarrow> expiation c \<and> \<not> judiciallyPunished c"
    "\<forall> c. judiciallyPunished c \<longrightarrow> owedPenalty c"
  shows "(\<not> owedPenalty compelled \<and> \<not> judiciallyPunished compelled) \<and> (expiation mistaken \<and> \<not> judiciallyPunished mistaken) \<and> \<not> (\<forall> c. expiation c \<longrightarrow> judiciallyPunished c)"
  using assms by blast

lemma the_objection_compares_an_eightfold_civil_catalogue_with_six_classes_it_finds_in_the_law:
  fixes exile servitude :: "'k"
    and listed foundInExamples :: "'k \<Rightarrow> bool"
  assumes "listed exile \<and> listed servitude"
    "\<not> foundInExamples exile \<and> \<not> foundInExamples servitude"
    "exile \<noteq> servitude"
  shows "(listed exile \<and> \<not> foundInExamples exile) \<and> (listed servitude \<and> \<not> foundInExamples servitude) \<and> exile \<noteq> servitude \<and> \<not> (\<forall> k. listed k \<longrightarrow> foundInExamples k)"
  using assms by blast

lemma residence_in_a_city_of_refuge_can_be_a_particular_exile_without_total_exclusion_from_the_people:
  fixes fugitive :: "'p"
    and remainsInPeople awayFromHome mayReturnAfterPriest totallyExcluded :: "'p \<Rightarrow> bool"
  assumes "remainsInPeople fugitive \<and> awayFromHome fugitive"
    "mayReturnAfterPriest fugitive"
    "\<forall> p. totallyExcluded p \<longrightarrow> \<not> remainsInPeople p"
  shows "(awayFromHome fugitive \<and> mayReturnAfterPriest fugitive \<and> \<not> totallyExcluded fugitive) \<and> \<not> (\<forall> p. awayFromHome p \<longrightarrow> totallyExcluded p)"
  using assms by blast

lemma the_absence_of_moral_fault_in_a_nonrational_animal_defeats_a_retributive_argument_directed_to_that_animal_as_culpable:
  fixes animal :: "'a"
    and rational capableOfFault deservesForPersonalFault :: "'a \<Rightarrow> bool"
  assumes "\<not> rational animal"
    "\<forall> a. capableOfFault a \<longrightarrow> rational a"
    "\<forall> a. deservesForPersonalFault a \<longrightarrow> capableOfFault a"
  shows "\<not> capableOfFault animal \<and> \<not> deservesForPersonalFault animal"
  using assms by blast

lemma prior_notice_can_affect_the_owners_responsibility_although_the_animal_remains_incapable_of_personal_guilt:
  fixes forewarned unforeseen :: "'c"
    and priorNotice couldPrevent failedToGuard responsible animalGuilty :: "'c \<Rightarrow> bool"
  assumes "priorNotice forewarned \<and> failedToGuard forewarned"
    "\<not> priorNotice unforeseen"
    "\<forall> c. priorNotice c \<longrightarrow> couldPrevent c"
    "\<forall> c. couldPrevent c \<longrightarrow> failedToGuard c \<longrightarrow> responsible c"
    "\<forall> c. \<not> animalGuilty c"
  shows "(responsible forewarned \<and> \<not> animalGuilty forewarned) \<and> forewarned \<noteq> unforeseen"
  using assms by metis

lemma the_rite_for_an_unidentified_killer_fails_as_a_substitution_of_equal_penalties_under_the_valuation_assumed_by_the_objection:
  fixes animal humanLife :: "'v"
    and less :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and fullyRepays :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
  assumes "less animal humanLife"
    "\<forall> a b. fullyRepays a b \<longrightarrow> \<not> less a b"
  shows "\<not> fullyRepays animal humanLife"
  using assms by blast

lemma an_inquiry_that_ceases_on_receiving_information_need_not_itself_pay_or_cancel_the_unidentified_offenders_debt:
  fixes identified unresolved :: "'c"
    and culpritNamed continueInquiry owesJustice :: "'c \<Rightarrow> bool"
  assumes "culpritNamed identified \<and> owesJustice identified"
    "\<not> culpritNamed unresolved"
    "\<forall> c. continueInquiry c \<longleftrightarrow> \<not> culpritNamed c"
  shows "(\<not> continueInquiry identified \<and> owesJustice identified) \<and> continueInquiry unresolved \<and> \<not> (\<forall> c. \<not> continueInquiry c \<longrightarrow> \<not> owesJustice c)"
  using assms by blast

end
