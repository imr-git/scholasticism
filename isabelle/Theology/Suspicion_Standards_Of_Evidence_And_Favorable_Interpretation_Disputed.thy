theory Suspicion_Standards_Of_Evidence_And_Favorable_Interpretation_Disputed
  imports The_Judges_Act_Its_Grounds_And_Its_Limits_Disputed
begin

lemma requiring_demonstrative_certainty_for_every_licit_judgment_would_exclude_judgments_on_contingent_acts:
  fixes contingent demonstrativelyCertain licit :: "'c \<Rightarrow> bool"
    and humanCase :: "'c"
  assumes "contingent humanCase"
    "\<forall> c. contingent c \<longrightarrow> \<not> demonstrativelyCertain c"
    "\<forall> c. licit c \<longrightarrow> demonstrativelyCertain c"
  shows "\<not> licit humanCase"
  using assms by blast

lemma excluding_every_inward_attitude_from_neighborly_injury_would_exempt_an_inward_suspicion_under_the_objectors_criterion:
  fixes staysInward injuresNeighbor illicit :: "'a \<Rightarrow> bool"
    and suspicion :: "'a"
  assumes "staysInward suspicion"
    "\<forall> a. staysInward a \<longrightarrow> \<not> injuresNeighbor a"
    "\<forall> a. illicit a \<longrightarrow> injuresNeighbor a"
  shows "\<not> illicit suspicion"
  using assms by blast

lemma the_unavoidability_of_some_suspicions_conflicts_with_treating_every_first_movement_as_a_deliberate_grave_injustice:
  fixes firstSuspicion deliberateGraveWrong :: "'a \<Rightarrow> bool"
    and movement :: "'a"
  assumes "firstSuspicion movement"
    "\<not> deliberateGraveWrong movement"
  shows "\<not> (\<forall> a. firstSuspicion a \<longrightarrow> deliberateGraveWrong a)"
  using assms by blast

lemma chrysostoms_reading_of_matthew_distinguishes_correction_in_benevolence_from_contemptuous_condemnation_on_suspicion:
  fixes benevolentCorrection contemptuousCondemnation prohibited :: "'a \<Rightarrow> bool"
    and advice dismissal :: "'a"
  assumes "benevolentCorrection advice \<and> contemptuousCondemnation dismissal"
    "\<forall> a. contemptuousCondemnation a \<longrightarrow> prohibited a"
    "\<not> prohibited advice"
  shows "prohibited dismissal \<and> \<not> prohibited advice"
  using assms by blast

lemma competent_witnesses_can_satisfy_a_standard_for_contingent_human_affairs_without_demonstrative_certainty:
  fixes adequatelyAttested practicalCertainty demonstrative :: "'c \<Rightarrow> bool"
    and dispute :: "'c"
  assumes "adequatelyAttested dispute"
    "\<forall> c. adequatelyAttested c \<longrightarrow> practicalCertainty c"
    "\<not> demonstrative dispute"
  shows "practicalCertainty dispute \<and> \<not> demonstrative dispute"
  using assms by blast

lemma a_definitive_adverse_opinion_without_adequate_cause_fails_the_measure_of_respect_due_to_a_neighbor:
  fixes adequateCause rightlyAdverse :: "'c \<Rightarrow> bool"
    and disputed :: "'c"
  assumes "\<not> adequateCause disputed"
    "\<forall> c. rightlyAdverse c \<longrightarrow> adequateCause c"
  shows "\<not> rightlyAdverse disputed"
  using assms by (rule a_doubt_without_sufficient_cause_leaves_an_adverse_interpretation_unwarranted)

lemma turning_suspicion_into_an_external_unjust_verdict_supplies_the_condition_for_direct_injustice_in_the_judicial_act:
  fixes unjust opposedToCharity mortalInKind :: "'a \<Rightarrow> bool"
    and harms :: "'a \<Rightarrow> 'p \<Rightarrow> bool"
    and verdict :: "'a"
  assumes "unjust verdict"
    "\<forall> a. unjust a \<longrightarrow> (\<exists> p. harms a p)"
    "\<forall> a p. harms a p \<longrightarrow> opposedToCharity a"
    "\<forall> a. opposedToCharity a \<longrightarrow> mortalInKind a"
  shows "mortalInKind verdict"
  using assms by (rule injustice_opposes_the_neighbors_good_that_charity_wills)

lemma the_objection_favors_an_adverse_interpretation_only_under_a_rule_of_following_the_more_frequent_outcome:
  fixes adverseMoreFrequent preferAdverse :: "'c \<Rightarrow> bool"
    and doubtful :: "'c"
  assumes "adverseMoreFrequent doubtful"
    "\<forall> c. adverseMoreFrequent c \<longrightarrow> preferAdverse c"
  shows "preferAdverse doubtful"
  using assms by blast

lemma impartial_appraisal_would_exclude_a_favorable_reading_if_all_asymmetry_in_personal_judgment_were_bias:
  fixes impartial selectsFavorable biased :: "'p \<Rightarrow> bool"
    and evaluator :: "'p"
  assumes "impartial evaluator"
    "\<forall> p. selectsFavorable p \<longrightarrow> biased p"
    "\<forall> p. impartial p \<longrightarrow> \<not> biased p"
  shows "\<not> selectsFavorable evaluator"
  using assms by blast

lemma job_on_fear_of_ones_own_works_supports_adverse_judgment_of_ones_neighbor_only_if_the_two_attitudes_have_the_same_function:
  fixes selfPrecaution adverseDeterminationOfOther :: "'c \<Rightarrow> bool"
    and doubt :: "'c"
  assumes "selfPrecaution doubt"
    "\<forall> c. selfPrecaution c \<longrightarrow> adverseDeterminationOfOther c"
  shows "adverseDeterminationOfOther doubt"
  using assms by blast

lemma the_gloss_on_romans_fourteen_applies_a_favorable_presumption_to_the_doubtful_dietary_practice_of_another:
  fixes doubtful favorableReadingDue :: "'c \<Rightarrow> bool"
    and eating :: "'c"
  assumes "doubtful eating"
    "\<forall> c. doubtful c \<longrightarrow> favorableReadingDue c"
  shows "favorableReadingDue eating"
  using assms by blast

datatype doubt_policy = FavorPerson | PresumeAgainst
fun error_count :: "nat \<Rightarrow> nat \<Rightarrow> doubt_policy \<Rightarrow> nat" where
  "error_count good bad FavorPerson = bad" | "error_count good bad PresumeAgainst = good"
fun wrongful_imputations :: "nat \<Rightarrow> doubt_policy \<Rightarrow> nat" where
  "wrongful_imputations good FavorPerson = 0" | "wrongful_imputations good PresumeAgainst = good"

lemma a_rarer_false_adverse_verdict_can_wrong_someone_even_when_favorable_errors_are_more_frequent:
  "error_count 1 3 PresumeAgainst < error_count 1 3 FavorPerson \<and>
   wrongful_imputations 1 FavorPerson < wrongful_imputations 1 PresumeAgainst"
  by simp

lemma two_factually_mistaken_opinions_can_differ_in_the_injury_to_the_person_judged:
  fixes mistaken treatsWithContempt :: "'a \<Rightarrow> bool"
    and generous adverse :: "'a"
  assumes "mistaken generous \<and> mistaken adverse"
    "\<not> treatsWithContempt generous \<and> treatsWithContempt adverse"
  shows "(mistaken generous \<and> mistaken adverse) \<and> generous \<noteq> adverse"
  using assms by metis

lemma provision_for_a_more_serious_possibility_does_not_amount_to_an_adverse_finding_about_a_person:
  fixes coversGreater coversLesser adverseFinding :: "'r \<Rightarrow> bool"
    and remedy :: "'r"
  assumes "coversGreater remedy"
    "\<forall> r. coversGreater r \<longrightarrow> coversLesser r"
    "\<not> adverseFinding remedy"
  shows "coversLesser remedy \<and> \<not> adverseFinding remedy"
  using assms by blast

end
