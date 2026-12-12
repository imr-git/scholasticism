theory Benedicts_Twelve_Degrees_Their_Reversal_And_The_Different_Measures_Of_Humility_Disputed
  imports The_Comparison_Of_Mixed_Dispositions_And_Two_Foundations_Disputed
begin

datatype humility_degree = RemembranceOfGod | SettingAsideOwnWill | ObedienceDegree | PatienceDegree | ConfessionDegree | LowEstimateOfOwnWork | EsteemOfOthers | CommonRule | WaitingToSpeak | RestrainedLaughter | MeasuredSpeech | BearingDegree
definition benedict_order :: "humility_degree list" where
  "benedict_order = [RemembranceOfGod, SettingAsideOwnWill, ObedienceDegree, PatienceDegree, ConfessionDegree, LowEstimateOfOwnWork, EsteemOfOthers, CommonRule, WaitingToSpeak, RestrainedLaughter, MeasuredSpeech, BearingDegree]"
definition aquinas_order :: "humility_degree list" where
  "aquinas_order = [BearingDegree, MeasuredSpeech, RestrainedLaughter, WaitingToSpeak, CommonRule, EsteemOfOthers, LowEstimateOfOwnWork, ConfessionDegree, PatienceDegree, ObedienceDegree, SettingAsideOwnWill, RemembranceOfGod]"
lemma the_twelve_named_degrees_in_aquinass_objection_reverse_benedicts_order_without_adding_or_losing_a_degree:
  "aquinas_order = rev benedict_order \<and> length aquinas_order = 12 \<and> (\<forall>d. d \<in> set aquinas_order)"
proof (intro conjI)
  show "aquinas_order = rev benedict_order" by (simp add: aquinas_order_def benedict_order_def)
  show "length aquinas_order = 12" by (simp add: aquinas_order_def)
  show "\<forall>d. d \<in> set aquinas_order" by (intro allI, rename_tac d, case_tac d, simp_all add: aquinas_order_def)
qed

lemma the_priority_of_an_interior_disposition_as_a_cause_does_not_force_its_sign_to_be_exercised_last_in_training:
  fixes priorityInManifestation priorityInPractice :: "'s \<Rightarrow> 's \<Rightarrow> bool"
    and interior exterior :: "'s"
  assumes "priorityInManifestation interior exterior"
    "priorityInPractice exterior interior"
    "\<forall> a b. priorityInPractice a b \<longrightarrow> \<not> priorityInPractice b a"
  shows "\<not> (\<forall> a b. priorityInManifestation a b \<longrightarrow> priorityInPractice a b)"
  using assms by blast

lemma a_sevenfold_scheme_of_responses_to_low_estimation_need_not_exhaust_a_twelvefold_scheme_including_other_practices:
  fixes inSeven :: "'s \<Rightarrow> bool"
    and belongs :: "'s \<Rightarrow> 't"
    and sixth seventh root :: "'t"
  assumes "\<forall> s. inSeven s \<longrightarrow> belongs s = sixth \<or> belongs s = seventh"
    "root \<noteq> sixth \<and> root \<noteq> seventh"
  shows "\<not> (\<exists> s. inSeven s \<and> belongs s = root)"
  using assms by metis

lemma the_gloss_on_matthew_three_uses_status_of_the_other_person_as_its_threefold_measure:
  fixes self other :: "nat"
  shows "self < other \<or> self = other \<or> other < self"
  by arith

lemma the_absence_of_a_bound_on_personal_measures_does_not_preclude_a_finite_list_of_kinds_of_exercise:
  "length aquinas_order = 12 \<and> (\<forall>n::nat. \<exists>m. n < m)" by (auto simp: aquinas_order_def intro: exI[where x="Suc _"])

lemma acknowledging_a_hidden_gift_in_another_is_compatible_with_acknowledging_received_sufficiency_in_oneself:
  fixes hasGift :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and self other :: "'p"
    and first second :: "'g"
  assumes "hasGift other first \<and> \<not> hasGift self first"
    "hasGift self second"
  shows "\<exists> g. hasGift other g \<and> \<not> hasGift self g \<and> (\<exists> h. hasGift self h)"
  by (rule recognizing_a_neighbors_gift_does_not_require_denying_a_gift_in_oneself[where hasGift=hasGift and selfPerson=self and neighbor=other and first=first and second=second, OF assms])

lemma the_principal_order_from_grace_and_the_order_of_practice_to_inward_reform_are_distinct_relations:
  fixes graceOrder exerciseOrder :: "'s \<Rightarrow> 's \<Rightarrow> bool"
    and inward outward :: "'s"
  assumes "graceOrder inward outward"
    "exerciseOrder outward inward"
    "\<forall> a b. exerciseOrder a b \<longrightarrow> \<not> exerciseOrder b a"
  shows "graceOrder inward outward \<and> \<not> exerciseOrder inward outward"
  using assms by blast

datatype anselmian_aspect = InwardEstimate | ManifestationAspect | DispositionOfWill
definition anselmian_grouping where
  "anselmian_grouping = [InwardEstimate, InwardEstimate, ManifestationAspect, ManifestationAspect, DispositionOfWill, DispositionOfWill, DispositionOfWill]"
lemma the_seven_responses_in_the_anselmian_list_can_be_grouped_by_cognition_manifestation_and_will:
  "length (filter (\<lambda>x. x = InwardEstimate) anselmian_grouping) = 2 \<and>
   length (filter (\<lambda>x. x = ManifestationAspect) anselmian_grouping) = 2 \<and>
   length (filter (\<lambda>x. x = DispositionOfWill) anselmian_grouping) = 3"
  by (simp add: anselmian_grouping_def)

lemma different_practices_of_humility_can_be_addressed_to_people_of_identical_rank:
  fixes rank :: "'a \<Rightarrow> 'r"
    and kind :: "'a \<Rightarrow> 'k"
    and first second :: "'a"
  assumes "rank first = rank second"
    "kind first \<noteq> kind second"
  shows "\<not> (\<forall> a b. rank a = rank b \<longrightarrow> kind a = kind b)"
  using assms by blast

lemma the_measure_required_in_personal_circumstances_can_vary_even_within_one_kind_of_practice:
  fixes kind :: "'a \<Rightarrow> 'k"
    and measure :: "'a \<Rightarrow> 'm"
    and first second :: "'a"
  assumes "kind first = kind second"
    "measure first \<noteq> measure second"
  shows "\<not> (\<forall> a b. kind a = kind b \<longrightarrow> measure a = measure b)"
  using assms by blast

end
