theory Persons_Wronged_And_Persons_Responsible
  imports Circumstances_Harm_And_Foreseeability
begin

lemma if_the_recipients_inner_distress_were_the_exhaustive_measure_the_patience_of_a_virtuous_recipient_would_reduce_the_assessment:
  fixes patient disturbed :: "'p"
    and distress assessment :: "'p \<Rightarrow> nat"
  assumes "distress patient < distress disturbed"
    "\<forall> p. assessment p = distress p"
  shows "assessment patient < assessment disturbed"
  using assms by simp

lemma the_patient_recipients_freedom_from_inner_disturbance_does_not_rule_out_a_wrongful_attempt_to_disturb:
  fixes act :: "'a"
    and aimsToDisturb disturbs culpable :: "'a \<Rightarrow> bool"
  assumes "aimsToDisturb act"
    "\<not> disturbs act"
    "\<forall> a. aimsToDisturb a \<longrightarrow> culpable a"
  shows "(culpable act \<and> \<not> disturbs act) \<and> \<not> (\<forall> a. culpable a \<longrightarrow> disturbs a)"
  using assms by blast

lemma the_counterexample_about_ones_own_and_anothers_property_targets_an_unqualified_rule_that_closer_kinship_always_increases_gravity:
  fixes own other :: "'a"
    and proximity gravity :: "'a \<Rightarrow> nat"
  assumes "proximity other < proximity own"
    "gravity own < gravity other"
  shows "\<not> (\<forall> x y. proximity x < proximity y \<longrightarrow> gravity x < gravity y)"
  using assms by (metis less_asym)

lemma kinship_does_not_transfer_the_power_to_dispose_of_anothers_possessions_in_the_absence_of_consent:
  fixes actor kinsman :: "'p"
    and property :: "'g"
    and kin :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and owns consents mayDispose :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
  assumes "kin actor kinsman"
    "owns kinsman property"
    "\<not> consents kinsman property"
    "\<forall> g. owns kinsman g \<longrightarrow> mayDispose actor g \<longrightarrow> consents kinsman g"
  shows "(kin actor kinsman \<and> \<not> mayDispose actor property) \<and> \<not> (\<forall> g. owns kinsman g \<longrightarrow> mayDispose actor g)"
  using assms by blast

lemma the_objection_from_divine_impartiality_assumes_that_the_rich_and_poor_cases_differ_only_in_wealth:
  fixes rich poor :: "'p"
    and wealth :: "'p \<Rightarrow> nat"
    and injury :: "'p \<Rightarrow> nat"
  assumes "wealth poor < wealth rich"
    "injury poor = injury rich"
  shows "\<not> (\<forall> p q. wealth p < wealth q \<longrightarrow> injury p < injury q)"
  using assms by (metis less_irrefl)

lemma an_impartial_rule_based_on_the_number_affected_can_distinguish_two_cases_without_making_rank_itself_the_measure:
  fixes publicCase privateCase :: "'a"
    and scope assessment :: "'a \<Rightarrow> nat"
  assumes "scope privateCase < scope publicCase"
    "\<forall> a. assessment a = scope a"
  shows "assessment privateCase < assessment publicCase \<and> \<not> (\<forall> a b. assessment a = assessment b)"
  using assms by (metis less_irrefl)

lemma the_scriptural_examples_pick_out_different_relations_in_the_prophet_the_parent_and_the_ruler:
  fixes prophet parent ruler :: "'p"
    and divine kinship civic :: "'r"
    and relation :: "'p \<Rightarrow> 'r"
    and censured :: "'p \<Rightarrow> bool"
  assumes "censured prophet \<and> censured parent \<and> censured ruler"
    "relation prophet = divine \<and> relation parent = kinship \<and> relation ruler = civic"
    "divine \<noteq> civic"
  shows "(censured prophet \<and> censured parent \<and> censured ruler) \<and> \<not> (\<forall> p q. censured p \<longrightarrow> censured q \<longrightarrow> relation p = relation q)"
  using assms by metis

lemma injury_to_a_public_representative_can_involve_a_wider_community_and_thus_a_further_reason_for_aggravation:
  fixes publicAct :: "'a"
    and againstOffice publicInjury harmsMany aggravated :: "'a \<Rightarrow> bool"
  assumes "againstOffice publicAct"
    "\<forall> a. againstOffice a \<longrightarrow> publicInjury a"
    "\<forall> a. publicInjury a \<longrightarrow> harmsMany a"
    "\<forall> a. harmsMany a \<longrightarrow> aggravated a"
  shows "harmsMany publicAct \<and> aggravated publicAct"
proof -
  have p: "publicInjury publicAct" using assms(1,2) by blast
  note r = an_injury_can_extend_beyond_its_immediate_recipient[where publicInjury=publicInjury and harmsMany=harmsMany and aggravating=aggravated and a=publicAct, OF p assms(3,4)]
  from r p assms(3) show ?thesis by blast
qed

lemma hezekiahs_prayer_gives_a_case_of_pardon_for_ritual_deficiency_among_those_seeking_god_in_their_heart:
  fixes worshipper :: "'p"
    and seeksGod rituallyDeficient forgiven :: "'p \<Rightarrow> bool"
  assumes "seeksGod worshipper \<and> rituallyDeficient worshipper"
    "\<forall> p. seeksGod p \<longrightarrow> rituallyDeficient p \<longrightarrow> forgiven p"
  shows "(seeksGod worshipper \<and> forgiven worshipper) \<and> \<not> (\<forall> p. seeksGod p \<longrightarrow> rituallyDeficient p \<longrightarrow> \<not> forgiven p)"
  using assms by blast

lemma forgiveness_in_a_case_of_weakness_does_not_set_the_assessment_for_a_deliberate_violation_by_someone_in_office:
  fixes lapse choice :: "'a"
    and inadvertent pardoned :: "'a \<Rightarrow> bool"
  assumes "inadvertent lapse"
    "\<not> inadvertent choice"
    "\<forall> a. inadvertent a \<longrightarrow> pardoned a"
  shows "(pardoned lapse \<and> lapse \<noteq> choice) \<and> \<not> (\<forall> a. inadvertent a)"
  using assms by metis

lemma impartiality_requires_equal_assessment_in_cases_equal_in_relevant_features:
  fixes x y :: "'a"
    and relevant :: "'a \<Rightarrow> 'f"
    and assess :: "'f \<Rightarrow> nat"
  assumes "relevant x = relevant y"
  shows "assess (relevant x) = assess (relevant y)"
  using assms by metis

lemma a_common_measure_is_consistent_with_unequal_assessments_when_knowledge_or_an_office_changes_a_relevant_feature:
  fixes official other :: "'a"
    and responsibility assessment :: "'a \<Rightarrow> nat"
  assumes "responsibility other < responsibility official"
    "\<forall> a. assessment a = responsibility a"
  shows "assessment other < assessment official \<and> \<not> (\<forall> a b. assessment a = assessment b)"
  using assms by (metis less_irrefl)

lemma counting_the_good_gift_itself_as_the_reason_for_a_penalty_would_conflict_with_the_rule_against_harm_on_account_of_a_good:
  fixes gift :: "'g"
    and good lossBecauseOf :: "'g \<Rightarrow> bool"
  assumes "good gift"
    "\<forall> g. good g \<longrightarrow> \<not> lossBecauseOf g"
  shows "\<not> lossBecauseOf gift"
  using assms by blast

lemma possessing_a_good_office_can_be_common_to_a_faithful_and_an_unfaithful_holder_while_the_penalty_attaches_to_misuse:
  fixes faithful unfaithful :: "'p"
    and holds misuses penalized :: "'p \<Rightarrow> bool"
  assumes "holds faithful \<and> holds unfaithful"
    "\<not> misuses faithful \<and> misuses unfaithful"
    "\<forall> p. penalized p \<longleftrightarrow> misuses p"
  shows "(holds faithful \<and> \<not> penalized faithful) \<and> (holds unfaithful \<and> penalized unfaithful) \<and> \<not> (\<forall> p. holds p \<longrightarrow> penalized p)"
  using assms by blast

lemma isidores_comparison_allows_an_offense_pardoned_in_a_lesser_official_to_be_imputed_in_a_person_of_greater_responsibility:
  fixes lesser greater :: "'p"
    and high pardoned imputed :: "'p \<Rightarrow> bool"
  assumes "pardoned lesser \<and> \<not> imputed lesser"
    "high greater \<and> imputed greater"
  shows "(pardoned lesser \<and> imputed greater) \<and> lesser \<noteq> greater"
  using assms by metis

lemma a_deliberate_violation_of_the_justice_entrusted_to_an_official_can_aggravate_by_conflict_with_office:
  fixes official :: "'p"
    and guards violates breaches aggravated :: "'p \<Rightarrow> bool"
  assumes "guards official"
    "violates official"
    "\<forall> p. guards p \<longrightarrow> violates p \<longrightarrow> breaches p"
    "\<forall> p. breaches p \<longrightarrow> aggravated p"
  shows "breaches official \<and> aggravated official"
proof -
  note r = responsibility_of_office_can_aggravate_deliberate_fault[where guardsJustice=guards and violatesJustice=violates and breachesOffice=breaches and aggravated=aggravated and official=official, OF assms(1-4)]
  from r assms(1-3) show ?thesis by blast
qed

end
