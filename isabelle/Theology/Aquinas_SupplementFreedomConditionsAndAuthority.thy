theory Aquinas_SupplementFreedomConditionsAndAuthority
  imports Aquinas_SupplementChoiceAndGraveFear
begin

lemma one_sided_love_supports_a_one_sided_bond_only_if_the_signified_union_requires_no_reciprocal_response:
  fixes first second :: "'e"
    and loves bonded :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "loves first second \<and> \<not> loves second first"
      "(\<forall> x y. loves x y \<longrightarrow> bonded x y)"
  shows "bonded first second \<and> \<not> loves second first"
  using assms by blast

lemma a_later_marriage_implies_an_earlier_unilateral_bond_only_if_the_earlier_consent_cannot_remain_effective_until_a_later_free_assent:
  fixes first :: "'e"
    and laterBond wasBoundEarlier continuedAssent :: "'e \<Rightarrow> bool"
  assumes "laterBond first"
      "(\<forall> x. laterBond x \<longrightarrow> wasBoundEarlier x \<or> continuedAssent x)"
      "\<not> continuedAssent first"
  shows "wasBoundEarlier first"
  using assms by blast

lemma symmetry_of_spousal_status_transfers_an_impediment_at_either_term_to_its_reciprocal:
  fixes first second :: "'e"
    and spouseOf :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "(\<forall> x y. spouseOf x y \<longleftrightarrow> spouseOf y x)"
      "\<not> spouseOf second first"
  shows "\<not> spouseOf first second"
  using assms by blast

lemma a_person_can_love_without_friendship_when_the_other_does_not_return_the_love:
  fixes first second :: "'e"
    and loves friends :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "loves first second \<and> \<not> loves second first"
      "(\<forall> x y. friends x y \<longrightarrow> loves y x)"
  shows "loves first second \<and> \<not> friends first second"
  using assms by blast

lemma later_free_assent_works_only_if_the_other_consent_still_stands_at_that_moment:
  fixes laterTime :: "'e"
    and newlyFree formerStillAssents validBond :: "'e \<Rightarrow> bool"
  assumes "newlyFree laterTime"
      "(\<forall> t. validBond t \<longleftrightarrow> newlyFree t \<and> formerStillAssents t)"
  shows "validBond laterTime \<longleftrightarrow> formerStillAssents laterTime"
  using assms by blast

lemma all_conditions_would_block_present_consent_if_valid_words_had_to_exclude_every_conditional_expression:
  fixes words :: "'e"
    and conditional unqualified valid :: "'e \<Rightarrow> bool"
  assumes "conditional words"
      "(\<forall> x. conditional x \<longrightarrow> \<not> unqualified x)"
      "(\<forall> x. valid x \<longrightarrow> unqualified x)"
  shows "\<not> valid words"
  using assms by blast

lemma uncertainty_excludes_a_bond_only_when_the_condition_actually_leaves_the_undertaking_undetermined:
  fixes consent :: "'e"
    and underCondition uncertain sufficient :: "'e \<Rightarrow> bool"
  assumes "underCondition consent"
      "(\<forall> x. underCondition x \<longrightarrow> uncertain x)"
      "(\<forall> x. sufficient x \<longrightarrow> \<not> uncertain x)"
  shows "\<not> sufficient consent"
  using assms by blast

lemma an_operative_condition_in_another_contract_supports_the_possibility_of_conditioned_obligation:
  fixes contract :: "'e"
    and conditioned fulfilled effective :: "'e \<Rightarrow> bool"
  assumes "conditioned contract \<and> fulfilled contract"
      "(\<forall> x. conditioned x \<longrightarrow> fulfilled x \<longrightarrow> effective x)"
  shows "(\<exists> x. conditioned x \<and> effective x)"
  using assms by blast

datatype marriage_condition_in_time = PresentCompatible | PresentAgainstGoods | FutureNecessary | FutureContingent
fun condition_makes_present_bond :: "marriage_condition_in_time \<Rightarrow> bool \<Rightarrow> bool" where
  "condition_makes_present_bond PresentCompatible f = f" |
  "condition_makes_present_bond PresentAgainstGoods f = False" |
  "condition_makes_present_bond FutureNecessary f = True" |
  "condition_makes_present_bond FutureContingent f = False"

lemma a_present_condition_a_future_necessity_and_a_future_contingency_have_different_effects_on_present_consent:
  "(condition_makes_present_bond c f \<longleftrightarrow> (c = PresentCompatible \<and> f) \<or> c = FutureNecessary) \<and>
   (condition_makes_present_bond c True \<noteq> condition_makes_present_bond c False \<longleftrightarrow> c = PresentCompatible)"
  by (cases c; cases f) simp_all

lemma an_unrestricted_reading_of_colossians_would_extend_parental_commands_to_the_childs_choice_to_marry:
  fixes marriage :: "'e"
    and parentCommands mustObey :: "'e \<Rightarrow> bool"
  assumes "parentCommands marriage"
      "(\<forall> x. parentCommands x \<longrightarrow> mustObey x)"
  shows "mustObey marriage"
  using assms by blast

lemma isaacs_instruction_would_establish_unrestricted_parental_authority_only_if_every_such_command_were_independent_of_other_reasons:
  fixes isaacsCommand :: "'e"
    and authoritative independentPower :: "'e \<Rightarrow> bool"
  assumes "authoritative isaacsCommand"
      "(\<forall> x. authoritative x \<longrightarrow> independentPower x)"
  shows "independentPower isaacsCommand"
  using assms by blast

lemma a_parents_oath_would_establish_power_to_compel_only_if_it_unconditionally_guaranteed_the_childs_performance:
  fixes parent :: "'e"
    and swears unconditionalGuarantee canCompel :: "'e \<Rightarrow> bool"
  assumes "swears parent"
      "(\<forall> x. swears x \<longrightarrow> unconditionalGuarantee x)"
      "(\<forall> x. unconditionalGuarantee x \<longrightarrow> canCompel x)"
  shows "canCompel parent"
  using assms by blast

lemma a_bishops_public_office_establishes_parental_power_over_marriage_only_if_spiritual_and_bodily_parenthood_carry_the_same_authority:
  fixes pope parent :: "'e"
    and canRequireOffice canRequireMarriage :: "'e \<Rightarrow> bool"
  assumes "canRequireOffice pope"
      "(\<forall> x y. canRequireOffice x \<longrightarrow> canRequireMarriage y)"
  shows "canRequireMarriage parent"
  using assms by blast

lemma a_lawful_choice_of_religious_life_against_a_paternal_marriage_command_is_a_counterexample_to_unqualified_obedience:
  fixes child :: "'e"
    and commandedToMarry freeToEnterReligion :: "'e \<Rightarrow> bool"
    and universalDuty :: "bool"
  assumes "commandedToMarry child"
      "freeToEnterReligion child"
      "universalDuty \<longrightarrow> (\<forall> x. commandedToMarry x \<longrightarrow> \<not> freeToEnterReligion x)"
  shows "\<not> universalDuty"
  using assms by blast

lemma an_unratified_parental_betrothal_under_the_cited_law_counts_against_an_unrestricted_power_to_bind_children:
  fixes agreement :: "'e"
    and madeByParents childAssented binding :: "'e \<Rightarrow> bool"
    and unlimitedPower :: "bool"
  assumes "madeByParents agreement \<and> \<not> childAssented agreement"
      "(\<forall> x. binding x \<longrightarrow> childAssented x)"
      "unlimitedPower \<longrightarrow> (\<forall> x. madeByParents x \<longrightarrow> binding x)"
  shows "\<not> unlimitedPower"
  using assms by blast

lemma equal_personal_freedom_in_a_matter_excludes_a_duty_grounded_only_in_a_parents_superior_control:
  fixes marriage :: "'e"
    and personallyFree parentControls commandAloneBinds :: "'e \<Rightarrow> bool"
  assumes "personallyFree marriage"
      "(\<forall> x. personallyFree x \<longrightarrow> \<not> parentControls x)"
      "(\<forall> x. commandAloneBinds x \<longrightarrow> parentControls x)"
  shows "\<not> commandAloneBinds marriage"
  using assms by blast

lemma a_command_restating_an_independent_obligation_does_not_require_a_power_to_create_that_obligation:
  fixes jacob :: "'e"
    and independentlyBound commanded boundByPriorReason :: "'e \<Rightarrow> bool"
  assumes "independentlyBound jacob \<and> commanded jacob"
      "(\<forall> x. independentlyBound x \<longrightarrow> boundByPriorReason x)"
  shows "commanded jacob \<and> boundByPriorReason jacob"
  using assms by blast

lemma a_parents_conditional_undertaking_can_require_good_faith_encouragement_while_leaving_performance_dependent_on_the_childs_will:
  fixes family :: "'e"
    and parentsSwear childWills promisedPerformance parentsOweEffort :: "'e \<Rightarrow> bool"
  assumes "parentsSwear family"
      "\<not> childWills family"
      "(\<forall> x. promisedPerformance x \<longrightarrow> childWills x)"
      "(\<forall> x. parentsSwear x \<longrightarrow> parentsOweEffort x)"
  shows "parentsOweEffort family \<and> \<not> promisedPerformance family"
  using assms by blast

lemma the_public_stewardship_of_an_ecclesial_office_and_the_personal_marital_obligation_have_different_grounds_for_authority:
  fixes episcopacy marriage :: "'e"
    and publicStewardship personalBodilyObligation :: "'e \<Rightarrow> bool"
  assumes "publicStewardship episcopacy \<and> \<not> personalBodilyObligation episcopacy"
      "personalBodilyObligation marriage"
  shows "((\<exists> x. publicStewardship x \<and> \<not> personalBodilyObligation x)) \<and> episcopacy \<noteq> marriage"
  using assms by auto

end
