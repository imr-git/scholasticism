theory The_Generality_Of_Civil_Rules_Public_Capacity_And_The_Acts_Of_Virtue
  imports Moral_Force_Of_Law Practical_Judgment_The_Making_Of_Statutes_And_Their_Classification
begin

lemma a_single_judicial_sentence_counts_as_a_counterexample_to_general_legislation_if_every_legal_judgment_is_itself_a_statute:
  fixes sentence :: "'n"
    and legal enactment general :: "'n \<Rightarrow> bool"
  assumes "legal sentence \<and> \<not> general sentence"
    "\<forall> n. legal n \<longrightarrow> enactment n"
  shows "\<not> (\<forall> n. enactment n \<longrightarrow> general n)"
  using assms by blast

lemma a_privilege_can_be_particular_in_its_beneficiary_and_general_in_the_range_of_matters_it_covers:
  fixes person :: "'p"
    and first second :: "'m"
    and benefits :: "'p \<Rightarrow> bool"
    and covers :: "'p \<Rightarrow> 'm \<Rightarrow> bool"
  assumes "benefits person"
    "covers person first \<and> covers person second"
    "first \<noteq> second"
  shows "benefits person \<and> (\<exists> a b. covers person a \<and> covers person b \<and> a \<noteq> b) \<and> \<not> (\<forall> a b. covers person a \<longrightarrow> covers person b \<longrightarrow> a = b)"
  using assms by blast

lemma the_singularity_of_every_act_would_require_a_separate_rule_only_if_the_rule_had_to_match_its_objects_in_number:
  fixes first second :: "'a"
    and ruleFor :: "'a \<Rightarrow> 'r"
  assumes "first \<noteq> second"
    "\<forall> a b. ruleFor a = ruleFor b \<longrightarrow> a = b"
  shows "ruleFor first \<noteq> ruleFor second"
  using assms by blast

lemma knowing_several_acts_by_the_same_measure_explains_the_point_of_a_common_rule:
  fixes first second :: "'a"
    and standard :: "'r"
    and measureFor :: "'a \<Rightarrow> 'r"
  assumes "first \<noteq> second"
    "measureFor first = standard \<and> measureFor second = standard"
  shows "(measureFor first = measureFor second \<and> first \<noteq> second) \<and> \<not> (\<forall> a b. measureFor a = measureFor b \<longrightarrow> a = b)"
  using assms by metis

lemma an_exception_to_a_general_practical_measure_defeats_it_only_if_every_legitimate_measure_must_be_exceptionless:
  fixes rule :: "'r"
    and exception :: "'c"
    and law :: "'r \<Rightarrow> bool"
    and fits :: "'r \<Rightarrow> 'c \<Rightarrow> bool"
  assumes "\<not> fits rule exception"
    "\<forall> r. law r \<longrightarrow> (\<forall> c. fits r c)"
  shows "\<not> law rule"
  using assms by blast

lemma the_certainty_appropriate_to_a_contingent_subject_can_ground_a_general_rule_despite_a_genuine_exception:
  fixes rule :: "'r"
    and exception :: "'c"
    and forMost sufficientlyCertain :: "'r \<Rightarrow> bool"
    and fits :: "'r \<Rightarrow> 'c \<Rightarrow> bool"
  assumes "forMost rule"
    "\<forall> r. forMost r \<longrightarrow> sufficientlyCertain r"
    "\<not> fits rule exception"
  shows "sufficientlyCertain rule \<and> \<not> (\<forall> c. fits rule c)"
  using assms by blast

lemma a_case_of_only_isolated_occurrence_fails_the_jurists_usual_occurrence_criterion_for_framing_general_law:
  fixes isolated :: "'c"
    and recurs suitableGround :: "'c \<Rightarrow> bool"
  assumes "\<not> recurs isolated"
    "\<forall> c. suitableGround c \<longrightarrow> recurs c"
  shows "\<not> suitableGround isolated"
  using assms by blast

lemma isidores_goal_of_restraining_audacity_yields_a_prohibition_of_every_vice_only_under_an_exhaustive_condition_on_restraint:
  fixes vice banned :: "'a \<Rightarrow> bool"
    and audacityRestrained :: "bool"
  assumes "audacityRestrained"
    "audacityRestrained \<longrightarrow> (\<forall> a. vice a \<longrightarrow> banned a)"
  shows "\<forall> a. vice a \<longrightarrow> banned a"
  using assms by blast

lemma the_public_harm_in_audacity_explains_why_a_prohibition_of_injury_does_not_entail_a_prohibition_of_every_vice:
  fixes harm other :: "'a"
    and injury fault banned :: "'a \<Rightarrow> bool"
  assumes "injury harm"
    "\<forall> a. injury a \<longrightarrow> banned a"
    "fault other \<and> \<not> banned other"
  shows "banned harm \<and> \<not> (\<forall> a. fault a \<longrightarrow> banned a)"
  using assms by blast

lemma legislating_for_virtue_implies_immediate_prohibition_of_every_fault_only_if_the_whole_end_must_be_required_at_the_outset:
  fixes fault :: "'a"
    and avoidedInPerfection requiredNow :: "'a \<Rightarrow> bool"
  assumes "avoidedInPerfection fault"
    "\<forall> a. avoidedInPerfection a \<longrightarrow> requiredNow a"
  shows "requiredNow fault"
  using assms by blast

lemma the_risk_of_contempt_under_an_unbearable_burden_explains_the_gradual_introduction_of_discipline:
  fixes audience :: "'c"
    and unprepared immediateDemand contempt worse :: "'c \<Rightarrow> bool"
  assumes "unprepared audience"
    "\<forall> c. unprepared c \<longrightarrow> immediateDemand c \<longrightarrow> contempt c"
    "\<forall> c. contempt c \<longrightarrow> worse c"
  shows "(immediateDemand audience \<longrightarrow> worse audience) \<and> (\<not> worse audience \<longrightarrow> \<not> immediateDemand audience)"
  using assms by blast

lemma the_civil_law_would_have_to_repress_every_vice_if_its_derivation_preserved_every_prohibition_of_natural_law:
  fixes vice naturalBan civilBan :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. vice a \<longrightarrow> naturalBan a"
    "\<forall> a. naturalBan a \<longrightarrow> civilBan a"
  shows "\<forall> a. vice a \<longrightarrow> civilBan a"
  using assms by blast

lemma a_civil_law_can_rightly_leave_some_faults_unpunished_while_retaining_its_limited_participation_in_eternal_law:
  fixes fault offense :: "'a"
    and vice withinCapacity prohibited :: "'a \<Rightarrow> bool"
  assumes "vice fault"
    "\<not> withinCapacity fault"
    "\<forall> a. prohibited a \<longrightarrow> withinCapacity a"
    "prohibited offense"
  shows "(prohibited offense \<and> withinCapacity offense) \<and> \<not> (\<forall> a. vice a \<longrightarrow> prohibited a)"
proof -
  note boundary = civil_prohibition_need_not_cover_every_vice[where a=fault and vice=vice and withinPublicCapacity=withinCapacity and prohibited=prohibited, OF assms(1-3)]
  from boundary assms(3,4) show ?thesis by blast
qed

lemma a_deed_that_providence_judges_while_civil_law_leaves_it_unpunished_exhibits_a_vice_beyond_civil_prohibition:
  fixes deed :: "'a"
    and providentiallyJudged vice civillyPunished :: "'a \<Rightarrow> bool"
  assumes "providentiallyJudged deed \<and> \<not> civillyPunished deed"
    "\<forall> a. providentiallyJudged a \<longrightarrow> vice a"
  shows "\<exists> a. vice a \<and> \<not> civillyPunished a"
  using assms by blast

lemma the_existence_of_some_unprohibited_vices_defeats_an_exhaustive_requirement_for_the_opposite_acts_only_if_each_pair_is_equally_regulated:
  fixes vice :: "'a"
    and contrary :: "'a \<Rightarrow> 'a"
    and banned required :: "'a \<Rightarrow> bool"
  assumes "\<not> banned vice"
    "\<forall> a. required (contrary a) \<longrightarrow> banned a"
  shows "\<not> required (contrary vice)"
  using assms by blast

lemma requiring_an_act_of_each_virtue_and_prohibiting_an_act_of_each_vice_do_not_require_regulation_of_every_act_of_a_kind:
  fixes kind :: "'k"
    and publicAct privateAct :: "'a"
    and ofKind :: "'a \<Rightarrow> 'k \<Rightarrow> bool"
    and prescribed :: "'a \<Rightarrow> bool"
  assumes "ofKind publicAct kind \<and> ofKind privateAct kind"
    "prescribed publicAct \<and> \<not> prescribed privateAct"
  shows "(\<exists> a. ofKind a kind \<and> prescribed a) \<and> \<not> (\<forall> a. ofKind a kind \<longrightarrow> prescribed a)"
  using assms by blast

lemma excluding_acts_proceeding_from_perfect_virtue_from_immediate_command_does_not_settle_the_status_of_the_kind_of_deed:
  fixes deed :: "'a"
    and virtuous fromPerfectHabit commanded :: "'a \<Rightarrow> bool"
  assumes "virtuous deed"
    "\<forall> a. virtuous a \<longrightarrow> fromPerfectHabit a"
    "\<forall> a. fromPerfectHabit a \<longrightarrow> \<not> commanded a"
  shows "\<not> commanded deed"
  using assms by blast

lemma a_righteous_deed_can_fall_under_a_precept_before_the_agent_has_the_complete_manner_of_a_virtuous_person:
  fixes beginner :: "'a"
    and rightDeed commanded perfectedManner :: "'a \<Rightarrow> bool"
  assumes "rightDeed beginner"
    "\<forall> a. rightDeed a \<longrightarrow> commanded a"
    "\<not> perfectedManner beginner"
  shows "(rightDeed beginner \<and> commanded beginner) \<and> \<not> (\<forall> a. commanded a \<longrightarrow> perfectedManner a)"
  using assms by blast

lemma a_particular_virtuous_deed_wholly_outside_the_common_good_would_escape_civil_command:
  fixes deed :: "'a"
    and virtuous concernsCommon commanded :: "'a \<Rightarrow> bool"
  assumes "virtuous deed \<and> \<not> concernsCommon deed"
    "\<forall> a. commanded a \<longrightarrow> concernsCommon a"
  shows "\<not> (\<forall> a. virtuous a \<longrightarrow> commanded a)"
  using assms by blast

lemma an_indirect_contribution_through_civic_formation_can_bring_an_act_of_a_virtue_within_the_laws_scope:
  fixes virtue :: "'k"
    and deed :: "'a"
    and ofKind :: "'a \<Rightarrow> 'k \<Rightarrow> bool"
    and directlyPublic formsCitizens relevant :: "'a \<Rightarrow> bool"
  assumes "ofKind deed virtue"
    "formsCitizens deed"
    "\<forall> a. directlyPublic a \<longrightarrow> relevant a"
    "\<forall> a. formsCitizens a \<longrightarrow> relevant a"
  shows "\<exists> a. ofKind a virtue \<and> relevant a"
proof -
  have route: "directlyPublic deed \<or> formsCitizens deed" using assms(2) by blast
  note reach = human_law_reaches_virtue_through_the_common_good[where a=deed and directlyPublic=directlyPublic and supportsDiscipline=formsCitizens and relevantToLaw=relevant, OF route assms(3,4)]
  from reach assms(1) show ?thesis by blast
qed

lemma aristotles_examples_of_courage_temperance_and_gentleness_supply_prescribed_acts_from_more_than_one_virtue:
  fixes courage gentleness :: "'k"
    and strong mild :: "'a"
    and kind :: "'a \<Rightarrow> 'k"
    and prescribed :: "'a \<Rightarrow> bool"
  assumes "kind strong = courage \<and> kind mild = gentleness"
    "courage \<noteq> gentleness"
    "prescribed strong \<and> prescribed mild"
  shows "(prescribed strong \<and> prescribed mild) \<and> strong \<noteq> mild"
  using assms by metis

end
