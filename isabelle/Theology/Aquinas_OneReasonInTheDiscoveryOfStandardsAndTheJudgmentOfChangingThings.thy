theory Aquinas_OneReasonInTheDiscoveryOfStandardsAndTheJudgmentOfChangingThings
  imports Aquinas_ReasoningFromPrinciplesAndTestingConclusionsByReturnToThem Lombard_Consent_And_Free_Judgment_Arguments
begin

datatype subject_of_reason79 = EternalRule79 | TemporalMeasure79 | ContingentChoice79

fun temporal_subject79 :: "subject_of_reason79 \<Rightarrow> bool" where
  "temporal_subject79 EternalRule79 = False"
| "temporal_subject79 TemporalMeasure79 = True"
| "temporal_subject79 ContingentChoice79 = True"

fun necessary_subject79 :: "subject_of_reason79 \<Rightarrow> bool" where
  "necessary_subject79 EternalRule79 = True"
| "necessary_subject79 TemporalMeasure79 = True"
| "necessary_subject79 ContingentChoice79 = False"

lemma restricting_the_image_to_contemplation_distinguishes_offices_even_when_they_belong_to_one_mind:
  fixes higher lower :: "'person"
    and bearer :: "'person \<Rightarrow> 'kind"
    and image triad :: "'person \<Rightarrow> bool"
  assumes "image higher"
    "triad lower \<and> \<not> image lower"
    "bearer higher = bearer lower"
  shows "(higher \<noteq> lower \<and> triad lower \<and> bearer higher = bearer lower) \<and> \<not> (\<forall> x. triad x \<longrightarrow> image x)"
  using assms by metis

lemma the_asymmetry_of_the_rule_and_what_is_ruled_distinguishes_those_terms_but_does_not_yet_distinguish_their_faculty:
  fixes measure measured :: "'person"
    and regulates :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and faculty :: "'person \<Rightarrow> 'kind"
  assumes "regulates measure measured"
    "\<forall> p. \<not> regulates p p"
    "faculty measure = faculty measured"
  shows "(measure \<noteq> measured \<and> regulates measure measured) \<and> \<not> (\<forall> a b. regulates a b \<longrightarrow> faculty a \<noteq> faculty b)"
  using assms by metis

lemma equating_the_scientific_with_the_eternal_and_the_opinative_with_the_temporal_fails_for_a_necessary_proposition_about_temporal_things:
  shows "(temporal_subject79 TemporalMeasure79 \<and> necessary_subject79 TemporalMeasure79) \<and> \<not> (\<forall> s. necessary_subject79 s \<longrightarrow> \<not> temporal_subject79 s) \<and> \<not> (\<forall> s. temporal_subject79 s \<longrightarrow> \<not> necessary_subject79 s)"
  by (auto simp: temporal_subject79.simps necessary_subject79.simps; metis necessary_subject79.simps(2) temporal_subject79.simps(2))

lemma an_opinion_from_an_image_can_be_examined_and_rejected_so_the_initial_assent_is_distinct_from_the_verdict:
  fixes opinion judgingAct :: "'person"
    and proposalContent :: "'kind"
    and takes :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and faculty :: "'person \<Rightarrow> 'kind"
  assumes "takes opinion proposalContent"
    "\<not> takes judgingAct proposalContent"
    "faculty opinion = faculty judgingAct"
  shows "(opinion \<noteq> judgingAct \<and> faculty opinion = faculty judgingAct) \<and> \<not> (\<forall> x y. faculty x = faculty y \<longrightarrow> (takes x proposalContent \<longleftrightarrow> takes y proposalContent))"
  using assms by metis

lemma lombards_two_offices_of_a_single_reason_preserve_augustines_contrast_within_one_mind:
  fixes higher lower :: "'person"
    and bearer :: "'person \<Rightarrow> 'kind"
    and attendsEternal :: "'person \<Rightarrow> bool"
  assumes "bearer higher = bearer lower"
    "attendsEternal higher"
    "\<not> attendsEternal lower"
  shows "(higher \<noteq> lower \<and> bearer higher = bearer lower) \<and> \<not> (\<forall> x y. bearer x = bearer y \<longrightarrow> (attendsEternal x \<longleftrightarrow> attendsEternal y))"
  proof -
  note h = distinct_offices_of_one_reason_do_not_require_two_rational_souls[where higher=higher and lower=lower and bearer=bearer and attendsEternal=attendsEternal, OF assms]
  show ?thesis using h assms by blast
qed

lemma one_act_of_inquiry_can_discover_an_eternal_standard_through_a_temporal_effect_and_then_employ_it_to_judge_temporal_things:
  fixes effect standard caseAtHand :: "'kind"
    and known :: "'kind \<Rightarrow> bool"
    and evidences measuredBy :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and canJudge :: "'kind \<Rightarrow> bool"
  assumes "known effect"
    "evidences effect standard"
    "\<forall> x y. known x \<longrightarrow> evidences x y \<longrightarrow> known y"
    "measuredBy caseAtHand standard"
    "\<forall> x y. known y \<longrightarrow> measuredBy x y \<longrightarrow> canJudge x"
  shows "known standard \<and> canJudge caseAtHand"
  using assms by blast

lemma a_changeable_body_can_be_judged_by_a_distinct_unchanging_measure_without_imparting_its_change_to_the_measure:
  fixes body standard :: "'kind"
    and changes immutable :: "'kind \<Rightarrow> bool"
    and judgedBy :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "changes body"
    "immutable standard"
    "\<forall> x. immutable x \<longrightarrow> \<not> changes x"
    "judgedBy body standard"
  shows "(judgedBy body standard \<and> body \<noteq> standard \<and> \<not> changes standard) \<and> \<not> (\<forall> x y. judgedBy x y \<longrightarrow> changes x \<longrightarrow> changes y)"
  proof -
  note h = judging_a_changeable_body_by_an_unchanging_measure_distinguishes_the_measure_from_what_it_measures[where body=body and standard=standard and changes=changes and immutable=immutable and judgedBy=judgedBy, OF assms]
  show ?thesis using h assms by blast
qed

lemma a_geometrical_principle_and_the_optical_conclusion_drawn_from_it_can_belong_to_distinct_habits_of_one_power:
  fixes optical geometrical :: "'person"
    and optics geometry :: "'kind"
    and powerAt habitAt :: "'person \<Rightarrow> 'kind"
    and derivedFrom :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "powerAt optical = powerAt geometrical"
    "habitAt geometrical = geometry"
    "habitAt optical = optics"
    "geometry \<noteq> optics"
    "derivedFrom optical geometrical"
  shows "(powerAt optical = powerAt geometrical \<and> habitAt optical \<noteq> habitAt geometrical) \<and> derivedFrom optical geometrical"
  proof -
  note h = higher_and_lower_reason_share_a_faculty_across_distinct_offices[where eternal=geometrical and temporal=optical and wisdom=geometry and science=optics and powerAt=powerAt and habitAt=habitAt, OF assms(1-4)]
  show ?thesis using h assms by blast
qed

lemma a_partition_by_office_can_have_two_members_independent_of_the_number_of_underlying_powers:
  fixes upper lower :: "'person"
    and faculty :: "'person \<Rightarrow> 'kind"
  assumes "upper \<noteq> lower"
    "faculty upper = faculty lower"
  shows "(\<exists> a b. a \<noteq> b \<and> faculty a = faculty b) \<and> \<not> (\<forall> a b. faculty a = faculty b \<longrightarrow> a = b)"
  using assms by blast

lemma a_derived_principle_can_be_used_in_the_lower_office_and_be_regulated_by_a_principle_of_the_higher:
  fixes higher lower decision :: "'kind"
    and depends :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and governs :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "depends lower higher"
    "depends decision lower"
    "\<forall> x y z. depends x y \<longrightarrow> depends y z \<longrightarrow> governs z x"
    "\<forall> x. \<not> depends x x"
  shows "governs higher decision \<and> lower \<noteq> higher"
  using assms by metis

lemma aristotles_opinative_subjects_are_strictly_narrower_than_aquinass_temporal_subjects_on_his_examples:
  shows "((\<forall> s. \<not> necessary_subject79 s \<longrightarrow> temporal_subject79 s) \<and> (\<exists> s. temporal_subject79 s \<and> necessary_subject79 s)) \<and> temporal_subject79 ContingentChoice79 \<and> \<not> necessary_subject79 ContingentChoice79"
  proof -
  have inclusion: "\<forall>s. \<not> necessary_subject79 s \<longrightarrow> temporal_subject79 s" by (intro allI; case_tac s; simp)
  have witness: "\<exists>s. temporal_subject79 s \<and> necessary_subject79 s" by (rule exI[where x=TemporalMeasure79]; simp)
  show ?thesis using inclusion witness by simp
qed

lemma the_difference_between_demonstrating_a_property_and_forming_an_opinion_can_distinguish_habits_within_one_intellectual_power:
  fixes demonstrative opinative :: "'person"
    and habit power :: "'person \<Rightarrow> 'kind"
    and certain :: "'person \<Rightarrow> bool"
  assumes "certain demonstrative"
    "\<not> certain opinative"
    "\<forall> x y. habit x = habit y \<longrightarrow> (certain x \<longleftrightarrow> certain y)"
    "power demonstrative = power opinative"
  shows "(habit demonstrative \<noteq> habit opinative \<and> power demonstrative = power opinative) \<and> \<not> (\<forall> x y. power x = power y \<longrightarrow> habit x = habit y)"
  using assms by metis

lemma an_opinion_may_lean_to_one_side_before_a_certain_principle_determines_the_judgment_of_that_same_intellect:
  fixes opinion settled :: "'person"
    and faculty :: "'person \<Rightarrow> 'kind"
    and inclines fears examined approved :: "'person \<Rightarrow> bool"
  assumes "inclines opinion \<and> fears opinion"
    "examined settled \<and> approved settled"
    "\<forall> x. examined x \<longrightarrow> approved x \<longrightarrow> \<not> fears x"
    "faculty opinion = faculty settled"
  shows "(inclines opinion \<and> fears opinion \<and> \<not> fears settled) \<and> (opinion \<noteq> settled \<and> faculty opinion = faculty settled)"
  using assms by metis

end
