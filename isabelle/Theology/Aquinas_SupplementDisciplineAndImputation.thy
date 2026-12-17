theory Aquinas_SupplementDisciplineAndImputation
  imports Aquinas_SupplementFreedomForOfficeAndTheSignOfPeace
begin

datatype level_of_promotion = MinorOrders | MajorOrders | EpiscopalCare
datatype strength_of_discernment_requirement = FittingOnly | RequiredByPrecept | ConstitutiveForReceipt

fun discernment_required_for where
  "discernment_required_for MinorOrders = FittingOnly" |
  "discernment_required_for MajorOrders = RequiredByPrecept" |
  "discernment_required_for EpiscopalCare = ConstitutiveForReceipt"

lemma the_historical_account_assigns_three_different_strengths_to_the_need_for_present_discernment:
  "(discernment_required_for g = FittingOnly \<longleftrightarrow> g = MinorOrders) \<and>
   (discernment_required_for g = RequiredByPrecept \<longleftrightarrow> g = MajorOrders) \<and>
   (discernment_required_for g = ConstitutiveForReceipt \<longleftrightarrow> g = EpiscopalCare)"
  by (cases g) simp_all

lemma a_rule_against_inherited_guilt_bars_a_disciplinary_impediment_only_if_the_impediment_imputes_the_parents_fault:
  fixes child :: "'e"
    and bearsParentalGuilt subjectToHistoricalImpediment :: "'e \<Rightarrow> bool"
  assumes "\<not> bearsParentalGuilt child"
      "(\<forall> x. subjectToHistoricalImpediment x \<longrightarrow> bearsParentalGuilt x)"
  shows "\<not> subjectToHistoricalImpediment child"
  using assms by blast

lemma failure_of_a_bar_for_every_prior_personal_fault_excludes_a_birth_based_bar_only_under_the_proposed_comparative_rule:
  fixes candidate :: "'e"
    and barredForPersonalAct barredForParentage :: "'e \<Rightarrow> bool"
  assumes "\<not> barredForPersonalAct candidate"
      "(\<forall> x. barredForParentage x \<longrightarrow> barredForPersonalAct x)"
  shows "\<not> barredForParentage candidate"
  using assms by blast

lemma the_argument_from_deuteronomy_requires_a_transfer_from_the_ancient_assembly_to_ecclesial_promotion:
  fixes candidate :: "'e"
    and excludedFromAncientAssembly historicallyEligible :: "'e \<Rightarrow> bool"
  assumes "excludedFromAncientAssembly candidate"
      "(\<forall> x. historicallyEligible x \<longrightarrow> \<not> excludedFromAncientAssembly x)"
  shows "\<not> historicallyEligible candidate"
  using assms by blast

lemma a_birth_related_disciplinary_impediment_need_not_impute_parents_moral_fault_to_a_child:
  fixes candidate :: "'e"
    and historicallyIrregular guiltyOfParentsAct :: "'e \<Rightarrow> bool"
  assumes "historicallyIrregular candidate"
      "\<not> guiltyOfParentsAct candidate"
  shows "\<not> ((\<forall> x. historicallyIrregular x \<longrightarrow> guiltyOfParentsAct x))"
  using assms by blast

lemma repentance_can_change_the_status_of_a_chosen_act_without_changing_a_fact_about_ones_birth:
  fixes earlierAct birthCircumstance :: "'e"
    and alterableByRepentance :: "'e \<Rightarrow> bool"
  assumes "alterableByRepentance earlierAct"
      "\<not> alterableByRepentance birthCircumstance"
  shows "earlierAct \<noteq> birthCircumstance \<and> \<not> ((\<forall> x. alterableByRepentance x))"
  using assms by metis

lemma the_prohibition_on_adding_affliction_reaches_exclusion_from_office_only_if_that_exclusion_counts_as_a_further_affliction:
  fixes candidate :: "'e"
    and afflicted barred furtherAffliction :: "'e \<Rightarrow> bool"
  assumes "afflicted candidate"
      "(\<forall> x. afflicted x \<longrightarrow> barred x \<longrightarrow> furtherAffliction x)"
      "(\<forall> x. afflicted x \<longrightarrow> \<not> furtherAffliction x)"
  shows "\<not> barred candidate"
  using assms by blast

lemma the_case_of_ordination_before_discretion_supports_an_analogy_only_if_less_important_requirements_transfer_uniformly:
  fixes ageCase bodyCase :: "'e"
    and lesserRequirementThan :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and canReceive :: "'e \<Rightarrow> bool"
  assumes "lesserRequirementThan bodyCase ageCase"
      "canReceive ageCase"
      "(\<forall> x y. lesserRequirementThan x y \<longrightarrow> canReceive y \<longrightarrow> canReceive x)"
  shows "canReceive bodyCase"
  using assms by blast

lemma the_case_for_a_stronger_restriction_needs_a_continuity_rule_between_the_two_ministries:
  fixes oldLaw newLaw :: "'e"
    and greaterRitualDemand :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and appliesRestriction :: "'e \<Rightarrow> bool"
  assumes "appliesRestriction oldLaw"
      "greaterRitualDemand newLaw oldLaw"
      "(\<forall> x y. greaterRitualDemand x y \<longrightarrow> appliesRestriction y \<longrightarrow> appliesRestriction x)"
  shows "appliesRestriction newLaw"
  using assms by blast

end
