theory Aquinas_BirthBaptismAndTheBeginningOfAPersonalCharge
  imports Aquinas_GuardianshipAlongTheWayAndServiceToChrist
begin

lemma applying_the_baptismal_date_to_every_ministry_requires_that_no_effect_of_the_ministry_precede_the_inheritance:
  fixes birth baptism :: "nat"
    and ministry inheritance :: "nat \<Rightarrow> bool"
  assumes "birth < baptism"
    "\<forall> t. inheritance t \<longrightarrow> baptism \<le> t"
    "ministry birth"
  shows "(ministry birth \<and> \<not> inheritance birth) \<and> \<not> (\<forall> t. ministry t \<longrightarrow> inheritance t)"
  using assms by fastforce

lemma an_inability_to_receive_teaching_excludes_guardianship_only_on_a_premise_that_every_protective_act_is_instruction:
  fixes aversion :: "'act"
    and protects teaches usesReason :: "'act \<Rightarrow> bool"
  assumes "\<not> usesReason aversion"
    "\<forall> e. teaches e \<longrightarrow> usesReason e"
    "protects aversion"
  shows "(protects aversion \<and> \<not> teaches aversion) \<and> \<not> (\<forall> e. protects e \<longrightarrow> teaches e)"
  using assms by blast

lemma a_rational_soul_present_before_and_after_birth_does_not_by_itself_date_the_beginning_of_a_separate_charge:
  fixes womb born :: "'stage"
    and rational separateCharge :: "'stage \<Rightarrow> bool"
  assumes "rational womb \<and> rational born"
    "\<not> separateCharge womb \<and> separateCharge born"
  shows "womb \<noteq> born \<and> \<not> (\<forall> x y. rational x \<longrightarrow> rational y \<longrightarrow> (separateCharge x \<longleftrightarrow> separateCharge y))"
  using assms by metis

lemma jeromes_assignment_from_birth_excludes_an_initial_gap_even_where_baptism_occurs_later:
  fixes birth baptism :: "nat"
    and appointed :: "nat \<Rightarrow> bool"
  assumes "\<forall> t. birth \<le> t \<longrightarrow> appointed t"
    "birth < baptism"
  shows "(\<exists> t. t < baptism \<and> appointed t) \<and> \<not> (\<forall> t. appointed t \<longrightarrow> baptism \<le> t)"
  using assms by fastforce

lemma a_benefit_of_rational_nature_and_a_benefit_of_baptism_can_begin_at_different_stages_for_the_same_child:
  fixes birth baptism :: "'stage"
    and rational baptized guarded eligibleForSacrament :: "'stage \<Rightarrow> bool"
  assumes "rational birth"
    "\<not> baptized birth"
    "\<forall> x. rational x \<longrightarrow> guarded x"
    "baptized baptism"
    "\<forall> x. eligibleForSacrament x \<longleftrightarrow> baptized x"
  shows "(guarded birth \<and> \<not> eligibleForSacrament birth) \<and> eligibleForSacrament baptism \<and> birth \<noteq> baptism"
  using a_benefit_attached_to_rational_nature_begins_with_birth[where newborn=birth and rational=rational and baptized=baptized and guarded=guarded, OF assms(1-3)] assms(2,4,5) by metis

lemma changing_from_unbelief_to_faith_in_the_ward_does_not_require_a_corresponding_change_in_the_goodness_of_the_guardian:
  fixes early late :: "'stage"
    and believes confirmed goodGuardian :: "'stage \<Rightarrow> bool"
  assumes "\<not> believes early \<and> believes late"
    "\<forall> t. confirmed t"
    "\<forall> t. confirmed t \<longrightarrow> goodGuardian t"
  shows "(goodGuardian early \<and> goodGuardian late \<and> early \<noteq> late) \<and> \<not> (\<forall> t. goodGuardian t \<longleftrightarrow> believes t)"
  using assms by metis

lemma the_saving_effect_can_be_confined_to_the_heirs_while_the_protective_effect_reaches_others:
  fixes other :: "'person"
    and inherits restrained receivesHelp :: "'person \<Rightarrow> bool"
  assumes "\<not> inherits other \<and> restrained other"
    "\<forall> p. restrained p \<longrightarrow> receivesHelp p"
    "\<forall> p. inherits p \<longrightarrow> receivesHelp p"
  shows "(\<forall> p. inherits p \<longrightarrow> receivesHelp p) \<and> (\<exists> p. receivesHelp p \<and> \<not> inherits p) \<and> \<not> (\<forall> p. receivesHelp p \<longrightarrow> inherits p)"
  using assms by blast

lemma preserving_an_infant_against_injury_is_a_present_exercise_of_an_office_whose_principal_teaching_effect_is_still_future:
  fixes care lesson :: "nat"
    and protects teaches exercised :: "nat \<Rightarrow> bool"
  assumes "care < lesson"
    "protects care \<and> \<not> teaches care"
    "teaches lesson"
    "\<forall> t. protects t \<or> teaches t \<longrightarrow> exercised t"
  shows "(exercised care \<and> exercised lesson \<and> care < lesson) \<and> \<not> (\<forall> t. exercised t \<longrightarrow> teaches t)"
  using assms by blast

lemma a_child_can_be_covered_through_the_mothers_commission_before_receiving_a_personal_commission_at_birth:
  fixes mothersGuardian ownGuardian :: "'agent"
    and womb birth :: "'stage"
    and connected personal :: "'stage \<Rightarrow> bool"
    and protects :: "'agent \<Rightarrow> 'stage \<Rightarrow> bool"
  assumes "connected womb \<and> \<not> personal womb"
    "\<forall> t. connected t \<longrightarrow> protects mothersGuardian t"
    "personal birth \<and> \<not> connected birth"
    "\<forall> t. personal t \<longrightarrow> protects ownGuardian t"
  shows "(protects mothersGuardian womb \<and> \<not> personal womb) \<and> (protects ownGuardian birth \<and> \<not> connected birth) \<and> \<not> (\<forall> a t. protects a t \<longrightarrow> personal t)"
  using assms by blast

lemma the_two_readings_of_birth_assign_the_same_guarded_child_different_dates_for_the_start_of_a_personal_charge:
  fixes infusion delivery :: "nat"
    and personalAccordingToBonaventure personalAccordingToThomas :: "nat \<Rightarrow> bool"
  assumes "infusion < delivery"
    "\<forall> t. personalAccordingToBonaventure t \<longleftrightarrow> infusion \<le> t"
    "\<forall> t. personalAccordingToThomas t \<longleftrightarrow> delivery \<le> t"
  shows "(personalAccordingToBonaventure infusion \<and> \<not> personalAccordingToThomas infusion) \<and> (personalAccordingToBonaventure delivery \<and> personalAccordingToThomas delivery) \<and> \<not> (\<forall> t. personalAccordingToBonaventure t \<longleftrightarrow> personalAccordingToThomas t)"
  using assms(2,3)[rule_format] assms(1) by (metis le_refl less_imp_le_nat not_le)

end
