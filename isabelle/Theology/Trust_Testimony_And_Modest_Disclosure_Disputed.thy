theory Trust_Testimony_And_Modest_Disclosure_Disputed
  imports Truth_As_A_Measure_And_Truthfulness_As_A_Virtue_Disputed
begin

lemma the_debt_objection_requires_excluding_every_kind_of_debt_from_truthful_disclosure:
  fixes associated due :: "'a \<Rightarrow> bool"
    and truthfulAct :: "'a"
  assumes "\<forall> a. associated a \<longrightarrow> due a"
    "\<not> due truthfulAct"
  shows "\<not> associated truthfulAct"
  using assms by blast

lemma the_objection_from_the_intellect_assumes_an_exclusive_locus_for_the_act_it_classifies:
  fixes intellectual willed partOfJustice :: "'a \<Rightarrow> bool"
    and manifestation :: "'a"
  assumes "intellectual manifestation"
    "\<forall> a. intellectual a \<longrightarrow> \<not> willed a"
    "\<forall> a. partOfJustice a \<longrightarrow> willed a"
  shows "\<not> partOfJustice manifestation"
  using assms by blast

lemma jeromes_three_descriptions_exclude_truthfulness_from_justice_only_given_an_exhaustive_division:
  fixes truthOfLife truthOfJustice truthOfTeaching attached :: "'a \<Rightarrow> bool"
    and truthfulness :: "'a"
  assumes "truthOfLife truthfulness \<or> truthOfJustice truthfulness \<or> truthOfTeaching truthfulness"
    "truthOfLife truthfulness \<longrightarrow> \<not> attached truthfulness"
    "truthOfJustice truthfulness \<longrightarrow> \<not> attached truthfulness"
    "truthOfTeaching truthfulness \<longrightarrow> \<not> attached truthfulness"
  shows "\<not> attached truthfulness"
  using assms by blast

lemma ciceros_enumeration_supports_the_inclusion_of_truthfulness_among_virtues_attached_to_justice:
  fixes listed attachedInCicero :: "'v \<Rightarrow> bool"
    and truthfulness :: "'v"
  assumes "listed truthfulness"
    "\<forall> v. listed v \<longrightarrow> attachedInCicero v"
  shows "attachedInCicero truthfulness"
  using assms by blast

lemma dependence_of_common_life_on_mutual_trust_gives_an_argument_for_a_debt_of_honesty:
  fixes sustainsTrust necessaryToCommonLife morallyDue legallyDue towardAnother :: "'a \<Rightarrow> bool"
    and speech :: "'a"
  assumes "sustainsTrust speech"
    "\<forall> a. sustainsTrust a \<longrightarrow> necessaryToCommonLife a"
    "\<forall> a. necessaryToCommonLife a \<longrightarrow> morallyDue a"
    "towardAnother speech"
    "\<not> legallyDue speech"
  shows "\<exists> a. towardAnother a \<and> morallyDue a \<and> \<not> legallyDue a"
  by (rule a_debt_of_truth_can_be_moral_without_being_a_strict_legal_debt[where disclosure=speech]) (use assms in auto)+

lemma intellectual_knowledge_and_willed_expression_can_concur_in_a_single_manifestation:
  fixes known expressedByCommand actOfWill :: "'a \<Rightarrow> bool"
    and speech :: "'a"
  assumes "known speech"
    "expressedByCommand speech"
    "\<forall> a. expressedByCommand a \<longrightarrow> actOfWill a"
  shows "\<exists> a. known a \<and> actOfWill a"
  using assms by blast

lemma teaching_as_manifesting_ones_knowledge_and_testimony_as_rendering_anothers_due_exhibit_different_principal_ends:
  fixes aim :: "'a \<Rightarrow> 'g"
    and teaching testimony :: "'a"
    and expressingKnowledge renderingDue :: "'g"
  assumes "aim teaching = expressingKnowledge"
    "aim testimony = renderingDue"
    "expressingKnowledge \<noteq> renderingDue"
  shows "aim teaching \<noteq> aim testimony"
  using assms by blast

lemma four_is_neither_three_nor_five_and_the_two_numerical_errors_are_equal_in_size:
  "(4::nat) \<noteq> 3 \<and> (4::nat) \<noteq> 5 \<and> (4::nat) - 3 = 5 - 4"
  by simp

lemma equal_numeric_displacement_on_either_side_leaves_no_nearer_extreme_in_the_objectors_measure:
  fixes dist :: "'x \<Rightarrow> 'x \<Rightarrow> nat"
    and center low high :: "'x"
  assumes "dist center low = dist center high"
  shows "\<not> (dist center low < dist center high)"
  using assms by simp

lemma adding_a_further_truth_is_compatible_with_the_first_while_denying_it_is_inconsistent_with_it:
  fixes P Q :: "bool"
  assumes "P"
    "Q"
  shows "(P \<and> Q) \<and> \<not> (P \<and> \<not> P)"
  using assms by blast

lemma aristotles_preference_for_modesty_admits_an_example_in_which_every_excellence_affirmed_is_genuine:
  fixes possessed disclosed :: "'g \<Rightarrow> bool"
    and lesser greater :: "'g"
  assumes "possessed lesser \<and> disclosed lesser"
    "possessed greater \<and> \<not> disclosed greater"
    "\<forall> g. disclosed g \<longrightarrow> possessed g"
  shows "(\<forall> g. disclosed g \<longrightarrow> possessed g) \<and> (\<exists> g. disclosed g) \<and> (\<exists> g. possessed g \<and> \<not> disclosed g)"
  by (rule modest_disclosure_can_be_true_without_disclosing_every_excellence[where lesser=lesser and greater=greater]) (use assms in auto)+

end
