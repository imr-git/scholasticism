theory Section_Refinements
  imports
    AccidentsL AccidentsLIV AccidentsXL AccidentsXLIII AccidentsXLIV AccidentsXLV
    AccidentsXLVII AccidentsXLVIII CausesXII CausesXIII CausesXIX CausesXV
    CausesXVI CausesXVII CausesXVIII CausesXX CausesXXI CausesXXII
    CausesXXIII CausesXXV CausesXXVI CausesXXVII Foundations01 Foundations02
    Foundations04 Foundations05 Foundations06 Foundations07 Foundations08 Foundations09
    Foundations10 Foundations11 Substances28 Substances30 Substances31 Substances32
    Substances33 Substances34 Substances35 Substances36 Substances37 Substances38
    Substances39
begin

text \<open>Each strengthened theorem has the canonical section conclusion. The
  accompanying lemma derives the replacement premises from the corresponding
  original assumptions. All other premises retain their original types.\<close>

text \<open>DM 1.2. The original declaration is @{thm [source] Foundations01.proper_aspects_of_metaphysics}.\<close>
context
  fixes v_substanceAspect :: "'s0"
    and v_materialSpecies :: "'s0"
    and v_canBeIndependentOfMatter :: "'s0 \<Rightarrow> bool"
    and v_needed :: "'s0 \<Rightarrow> bool"
    and v_investigated :: "'s0 \<Rightarrow> bool"
begin

private lemma proper_aspects_of_metaphysics_canonical_check:
  assumes h_scope: "\<forall>v0::'s0. v_investigated v0 \<longleftrightarrow> v_canBeIndependentOfMatter v0
      \<or> v_needed v0"
    and h_substanceAbstracts: "v_canBeIndependentOfMatter v_substanceAspect"
    and h_materialAsSuch: "\<not> v_canBeIndependentOfMatter v_materialSpecies \<and> \<not> v_needed
      v_materialSpecies"
  shows "v_investigated v_substanceAspect \<and> \<not> v_investigated v_materialSpecies"
  by (insert assms; rule Foundations01.proper_aspects_of_metaphysics; assumption)

lemma proper_aspects_of_metaphysics_premise_reduction:
  assumes h_scope: "\<forall>v0::'s0. v_investigated v0 \<longleftrightarrow> v_canBeIndependentOfMatter v0
      \<or> v_needed v0"
  shows "(v_canBeIndependentOfMatter v_substanceAspect \<or> v_needed v_substanceAspect \<longrightarrow>
      v_investigated v_substanceAspect) \<and> (v_investigated v_materialSpecies \<longrightarrow>
      v_canBeIndependentOfMatter v_materialSpecies \<or> v_needed v_materialSpecies)"
  using assms by blast+

lemma proper_aspects_of_metaphysics_with_reduced_premises:
  assumes h_scope: "(v_canBeIndependentOfMatter v_substanceAspect \<or> v_needed v_substanceAspect
      \<longrightarrow> v_investigated v_substanceAspect) \<and> (v_investigated v_materialSpecies
      \<longrightarrow> v_canBeIndependentOfMatter v_materialSpecies \<or> v_needed v_materialSpecies)"
    and h_substanceAbstracts: "v_canBeIndependentOfMatter v_substanceAspect"
    and h_materialAsSuch: "\<not> v_canBeIndependentOfMatter v_materialSpecies \<and> \<not> v_needed
      v_materialSpecies"
  shows "v_investigated v_substanceAspect \<and> \<not> v_investigated v_materialSpecies"
  using assms by blast

end

text \<open>DM 1.3. The original declaration is @{thm [source] Foundations01.unity_of_metaphysics}.\<close>
context
  fixes v_inquiryIntoImmaterialSubstances :: "'s0"
    and v_inquiryIntoUniversalAttributes :: "'s0"
    and v_respectOfInquiry :: "'s0 \<Rightarrow> 's1"
    and v_species :: "'s0 \<Rightarrow> 's1"
begin

private lemma unity_of_metaphysics_canonical_check:
  assumes h_sameAbstraction: "v_respectOfInquiry v_inquiryIntoImmaterialSubstances = v_respectOfInquiry
      v_inquiryIntoUniversalAttributes"
    and h_criterionOfIdentity: "\<forall>v0::'s0. \<forall>v1::'s0. v_respectOfInquiry v0 = v_respectOfInquiry
      v1 \<longrightarrow> v_species v0 = v_species v1"
  shows "\<exists>v0::'s1. v_species v_inquiryIntoImmaterialSubstances = v0 \<and> v_species
      v_inquiryIntoUniversalAttributes = v0"
  by (insert assms; rule Foundations01.unity_of_metaphysics; assumption)

lemma unity_of_metaphysics_premise_reduction:
  assumes h_criterionOfIdentity: "\<forall>v0::'s0. \<forall>v1::'s0. v_respectOfInquiry v0 = v_respectOfInquiry
      v1 \<longrightarrow> v_species v0 = v_species v1"
  shows "v_respectOfInquiry v_inquiryIntoImmaterialSubstances = v_respectOfInquiry
      v_inquiryIntoUniversalAttributes \<longrightarrow> v_species v_inquiryIntoImmaterialSubstances = v_species
      v_inquiryIntoUniversalAttributes"
  using assms by blast+

lemma unity_of_metaphysics_with_reduced_premises:
  assumes h_sameAbstraction: "v_respectOfInquiry v_inquiryIntoImmaterialSubstances = v_respectOfInquiry
      v_inquiryIntoUniversalAttributes"
    and h_criterionOfIdentity: "v_respectOfInquiry v_inquiryIntoImmaterialSubstances = v_respectOfInquiry
      v_inquiryIntoUniversalAttributes \<longrightarrow> v_species v_inquiryIntoImmaterialSubstances = v_species
      v_inquiryIntoUniversalAttributes"
  shows "\<exists>v0::'s1. v_species v_inquiryIntoImmaterialSubstances = v0 \<and> v_species
      v_inquiryIntoUniversalAttributes = v0"
  using assms by blast

end

text \<open>DM 1.4. The original declaration is @{thm [source] Foundations01.contemplation_and_service}.\<close>
context
  fixes v_metaphysics :: "'s0"
    and v_another :: "'s0"
    and v_immediateAim :: "'s0 \<Rightarrow> 's1"
    and v_truth :: "'s1"
    and v_aimsAtPractice :: "'s0 \<Rightarrow> bool"
    and v_defends :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_assists :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
begin

private lemma contemplation_and_service_canonical_check:
  assumes h_endsInTruth: "v_immediateAim v_metaphysics = v_truth"
    and h_contemplation: "\<forall>v0::'s0. v_immediateAim v0 = v_truth \<longrightarrow> \<not>
      v_aimsAtPractice v0"
    and h_defence: "v_defends v_metaphysics v_another"
    and h_help: "\<forall>v0::'s0. \<forall>v1::'s0. v_defends v0 v1 \<longrightarrow> v_assists v0 v1"
  shows "\<not> v_aimsAtPractice v_metaphysics \<and> v_assists v_metaphysics v_another"
  by (insert assms; rule Foundations01.contemplation_and_service; assumption)

lemma contemplation_and_service_premise_reduction:
  assumes h_contemplation: "\<forall>v0::'s0. v_immediateAim v0 = v_truth \<longrightarrow> \<not>
      v_aimsAtPractice v0"
    and h_help: "\<forall>v0::'s0. \<forall>v1::'s0. v_defends v0 v1 \<longrightarrow> v_assists v0 v1"
  shows "v_immediateAim v_metaphysics = v_truth \<longrightarrow> \<not> v_aimsAtPractice v_metaphysics"
  and "v_defends v_metaphysics v_another \<longrightarrow> v_assists v_metaphysics v_another"
  using assms by blast+

lemma contemplation_and_service_with_reduced_premises:
  assumes h_endsInTruth: "v_immediateAim v_metaphysics = v_truth"
    and h_contemplation: "v_immediateAim v_metaphysics = v_truth \<longrightarrow> \<not> v_aimsAtPractice
      v_metaphysics"
    and h_defence: "v_defends v_metaphysics v_another"
    and h_help: "v_defends v_metaphysics v_another \<longrightarrow> v_assists v_metaphysics v_another"
  shows "\<not> v_aimsAtPractice v_metaphysics \<and> v_assists v_metaphysics v_another"
  using assms by blast

end

text \<open>DM 1.5. The original declaration is @{thm [source] Foundations01.metaphysics_as_wisdom}.\<close>
context
  fixes v_metaphysics :: "'s0"
    and v_another :: "'s0"
    and v_truthForItself :: "'s0 \<Rightarrow> bool"
    and v_firstPrinciples :: "'s0 \<Rightarrow> bool"
    and v_firstCauses :: "'s0 \<Rightarrow> bool"
    and v_speculative :: "'s0 \<Rightarrow> bool"
    and v_wise :: "'s0 \<Rightarrow> bool"
    and v_independent :: "'s0 \<Rightarrow> bool"
    and v_subalternated :: "'s0 \<Rightarrow> bool"
begin

private lemma metaphysics_as_wisdom_canonical_check:
  assumes h_marks: "v_truthForItself v_metaphysics \<and> v_firstPrinciples v_metaphysics \<and> v_firstCauses
      v_metaphysics"
    and h_speculation: "\<forall>v0::'s0. v_truthForItself v0 \<longrightarrow> v_speculative v0"
    and h_wisdom: "\<forall>v0::'s0. v_speculative v0 \<longrightarrow> v_firstPrinciples v0 \<longrightarrow>
      v_firstCauses v0 \<longrightarrow> v_wise v0"
    and h_ownEvidence: "v_independent v_another"
    and h_subalternation: "\<forall>v0::'s0. v_subalternated v0 \<longrightarrow> \<not> v_independent v0"
  shows "v_speculative v_metaphysics \<and> v_wise v_metaphysics \<and> \<not> v_subalternated v_another"
  by (insert assms; rule Foundations01.metaphysics_as_wisdom; assumption)

lemma metaphysics_as_wisdom_premise_reduction:
  assumes h_speculation: "\<forall>v0::'s0. v_truthForItself v0 \<longrightarrow> v_speculative v0"
    and h_wisdom: "\<forall>v0::'s0. v_speculative v0 \<longrightarrow> v_firstPrinciples v0 \<longrightarrow>
      v_firstCauses v0 \<longrightarrow> v_wise v0"
    and h_subalternation: "\<forall>v0::'s0. v_subalternated v0 \<longrightarrow> \<not> v_independent v0"
  shows "v_truthForItself v_metaphysics \<longrightarrow> v_speculative v_metaphysics"
  and "v_speculative v_metaphysics \<longrightarrow> v_firstPrinciples v_metaphysics \<longrightarrow>
      v_firstCauses v_metaphysics \<longrightarrow> v_wise v_metaphysics"
  and "v_subalternated v_another \<longrightarrow> \<not> v_independent v_another"
  using assms by blast+

lemma metaphysics_as_wisdom_with_reduced_premises:
  assumes h_marks: "v_truthForItself v_metaphysics \<and> v_firstPrinciples v_metaphysics \<and> v_firstCauses
      v_metaphysics"
    and h_speculation: "v_truthForItself v_metaphysics \<longrightarrow> v_speculative v_metaphysics"
    and h_wisdom: "v_speculative v_metaphysics \<longrightarrow> v_firstPrinciples v_metaphysics
      \<longrightarrow> v_firstCauses v_metaphysics \<longrightarrow> v_wise v_metaphysics"
    and h_ownEvidence: "v_independent v_another"
    and h_subalternation: "v_subalternated v_another \<longrightarrow> \<not> v_independent v_another"
  shows "v_speculative v_metaphysics \<and> v_wise v_metaphysics \<and> \<not> v_subalternated v_another"
  using assms by blast

end

text \<open>DM 1.6. The original declaration is @{thm [source] Foundations01.natural_desire_for_wisdom}.\<close>
context
  fixes v_wisdom :: "'s0"
    and v_science :: "'s0 \<Rightarrow> bool"
    and v_speculative :: "'s0 \<Rightarrow> bool"
    and v_atLeastAsDesirable :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
begin

private lemma natural_desire_for_wisdom_canonical_check:
  assumes h_highestSpeculative: "\<forall>v0::'s0. v_speculative v0 \<longrightarrow> v_atLeastAsDesirable
      v_wisdom v0"
    and h_priorityForUnderstanding: "\<forall>v0::'s0. v_science v0 \<longrightarrow> (\<exists>v1::'s0.
      v_speculative v1 \<and> v_atLeastAsDesirable v1 v0)"
    and h_transitive: "\<forall>v0::'s0. \<forall>v1::'s0. \<forall>v2::'s0. v_atLeastAsDesirable v0 v1
      \<longrightarrow> v_atLeastAsDesirable v1 v2 \<longrightarrow> v_atLeastAsDesirable v0 v2"
  shows "\<forall>topic0::'s0. v_science topic0 \<longrightarrow> v_atLeastAsDesirable v_wisdom topic0"
  by (insert assms; rule Foundations01.natural_desire_for_wisdom; assumption)

lemma natural_desire_for_wisdom_premise_reduction:
  assumes h_transitive: "\<forall>v0::'s0. \<forall>v1::'s0. \<forall>v2::'s0. v_atLeastAsDesirable v0 v1
      \<longrightarrow> v_atLeastAsDesirable v1 v2 \<longrightarrow> v_atLeastAsDesirable v0 v2"
  shows "\<forall>v0::'s0. \<forall>v1::'s0. v_atLeastAsDesirable v_wisdom v0 \<longrightarrow>
      v_atLeastAsDesirable v0 v1 \<longrightarrow> v_atLeastAsDesirable v_wisdom v1"
  using assms by blast+

lemma natural_desire_for_wisdom_with_reduced_premises:
  assumes h_highestSpeculative: "\<forall>v0::'s0. v_speculative v0 \<longrightarrow> v_atLeastAsDesirable
      v_wisdom v0"
    and h_priorityForUnderstanding: "\<forall>v0::'s0. v_science v0 \<longrightarrow> (\<exists>v1::'s0.
      v_speculative v1 \<and> v_atLeastAsDesirable v1 v0)"
    and h_transitive: "\<forall>v0::'s0. \<forall>v1::'s0. v_atLeastAsDesirable v_wisdom v0 \<longrightarrow>
      v_atLeastAsDesirable v0 v1 \<longrightarrow> v_atLeastAsDesirable v_wisdom v1"
  shows "\<forall>topic0::'s0. v_science topic0 \<longrightarrow> v_atLeastAsDesirable v_wisdom topic0"
  using assms by blast

end

text \<open>DM 2.1. The original declaration is @{thm [source] Foundations02.one_formal_concept}.\<close>
context
  fixes v_act :: "'s0"
    and v_substance :: "'s1"
    and v_accident :: "'s1"
    and v_conceivesAsBeing :: "'s0 \<Rightarrow> 's1 \<Rightarrow> bool"
    and v_thoughtOfOnlyOneCategory :: "'s0 \<Rightarrow> bool"
begin

private lemma one_formal_concept_canonical_check:
  assumes h_commonAct: "v_conceivesAsBeing v_act v_substance \<and> v_conceivesAsBeing v_act v_accident"
    and h_excludesGeneralThought: "\<forall>v0::'s0. v_thoughtOfOnlyOneCategory v0 \<longrightarrow> \<not>
      (v_conceivesAsBeing v0 v_substance \<and> v_conceivesAsBeing v0 v_accident)"
  shows "\<exists>v0::'s0. v_conceivesAsBeing v0 v_substance \<and> v_conceivesAsBeing v0 v_accident \<and>
      \<not> v_thoughtOfOnlyOneCategory v0"
  by (insert assms; rule Foundations02.one_formal_concept; assumption)

lemma one_formal_concept_premise_reduction:
  assumes h_excludesGeneralThought: "\<forall>v0::'s0. v_thoughtOfOnlyOneCategory v0 \<longrightarrow> \<not>
      (v_conceivesAsBeing v0 v_substance \<and> v_conceivesAsBeing v0 v_accident)"
  shows "v_thoughtOfOnlyOneCategory v_act \<longrightarrow> \<not> (v_conceivesAsBeing v_act v_substance \<and>
      v_conceivesAsBeing v_act v_accident)"
  using assms by blast+

lemma one_formal_concept_with_reduced_premises:
  assumes h_commonAct: "v_conceivesAsBeing v_act v_substance \<and> v_conceivesAsBeing v_act v_accident"
    and h_excludesGeneralThought: "v_thoughtOfOnlyOneCategory v_act \<longrightarrow> \<not> (v_conceivesAsBeing
      v_act v_substance \<and> v_conceivesAsBeing v_act v_accident)"
  shows "\<exists>v0::'s0. v_conceivesAsBeing v0 v_substance \<and> v_conceivesAsBeing v0 v_accident \<and>
      \<not> v_thoughtOfOnlyOneCategory v0"
  using assms by blast

end

text \<open>DM 2.2. The original declaration is @{thm [source] Foundations02.unity_of_objective_concept}.\<close>
context
  fixes v_beingAspect :: "'s1"
    and v_realBeing :: "'s0 \<Rightarrow> bool"
    and v_agreesIn :: "'s0 \<Rightarrow> 's1 \<Rightarrow> bool"
    and v_fallsUnder :: "'s0 \<Rightarrow> 's1 \<Rightarrow> bool"
begin

private lemma unity_of_objective_concept_canonical_check:
  assumes h_commonRespect: "\<forall>v0::'s0. v_realBeing v0 \<longrightarrow> v_agreesIn v0 v_beingAspect"
    and h_abstraction: "\<forall>v0::'s1. (\<forall>v1::'s0. v_realBeing v1 \<longrightarrow> v_agreesIn v1 v0)
      \<longrightarrow> (\<forall>v1::'s0. v_realBeing v1 \<longrightarrow> v_fallsUnder v1 v0)"
  shows "\<exists>v0::'s1. \<forall>v1::'s0. v_realBeing v1 \<longrightarrow> v_fallsUnder v1 v0"
  by (insert assms; rule Foundations02.unity_of_objective_concept; assumption)

lemma unity_of_objective_concept_premise_reduction:
  assumes h_abstraction: "\<forall>v0::'s1. (\<forall>v1::'s0. v_realBeing v1 \<longrightarrow> v_agreesIn v1
      v0) \<longrightarrow> (\<forall>v1::'s0. v_realBeing v1 \<longrightarrow> v_fallsUnder v1 v0)"
  shows "(\<forall>v0::'s0. v_realBeing v0 \<longrightarrow> v_agreesIn v0 v_beingAspect) \<longrightarrow>
      (\<forall>v0::'s0. v_realBeing v0 \<longrightarrow> v_fallsUnder v0 v_beingAspect)"
  using assms by blast+

lemma unity_of_objective_concept_with_reduced_premises:
  assumes h_commonRespect: "\<forall>v0::'s0. v_realBeing v0 \<longrightarrow> v_agreesIn v0 v_beingAspect"
    and h_abstraction: "(\<forall>v0::'s0. v_realBeing v0 \<longrightarrow> v_agreesIn v0 v_beingAspect)
      \<longrightarrow> (\<forall>v0::'s0. v_realBeing v0 \<longrightarrow> v_fallsUnder v0 v_beingAspect)"
  shows "\<exists>v0::'s1. \<forall>v1::'s0. v_realBeing v1 \<longrightarrow> v_fallsUnder v1 v0"
  using assms by blast

end

text \<open>DM 2.3. The original declaration is @{thm [source] Foundations02.no_separate_constituent_of_being}.\<close>
context
  fixes v_god :: "'s0"
    and v_beingAspect :: "'s1"
    and v_divineAspect :: "'s1"
    and v_abstractsFrom :: "'s1 \<Rightarrow> 's1 \<Rightarrow> bool"
    and v_reallyDistinctIn :: "'s0 \<Rightarrow> 's1 \<Rightarrow> 's1 \<Rightarrow> bool"
begin

private lemma no_separate_constituent_of_being_canonical_check:
  assumes h_precision: "v_abstractsFrom v_beingAspect v_divineAspect"
    and h_simplicity: "\<forall>v0::'s1. \<forall>v1::'s1. \<not> v_reallyDistinctIn v_god v0 v1"
  shows "\<not> (\<forall>v0::'s1. \<forall>v1::'s1. v_abstractsFrom v0 v1 \<longrightarrow> v_reallyDistinctIn
      v_god v0 v1)"
  by (insert assms; rule Foundations02.no_separate_constituent_of_being; assumption)

lemma no_separate_constituent_of_being_premise_reduction:
  assumes h_simplicity: "\<forall>v0::'s1. \<forall>v1::'s1. \<not> v_reallyDistinctIn v_god v0 v1"
  shows "\<not> v_reallyDistinctIn v_god v_beingAspect v_divineAspect"
  using assms by blast+

lemma no_separate_constituent_of_being_with_reduced_premises:
  assumes h_precision: "v_abstractsFrom v_beingAspect v_divineAspect"
    and h_simplicity: "\<not> v_reallyDistinctIn v_god v_beingAspect v_divineAspect"
  shows "\<not> (\<forall>v0::'s1. \<forall>v1::'s1. v_abstractsFrom v0 v1 \<longrightarrow> v_reallyDistinctIn
      v_god v0 v1)"
  using assms by blast

end

text \<open>DM 4.1. The original declaration is @{thm [source] Foundations04.unity_adds_indivision}.\<close>
context
  fixes v_being :: "'s0 \<Rightarrow> bool"
    and v_divided :: "'s0 \<Rightarrow> bool"
    and v_one :: "'s0 \<Rightarrow> bool"
    and v_x :: "'s0"
    and v_y :: "'s0"
begin

private lemma unity_adds_indivision_canonical_check:
  assumes h_unit: "\<forall>v0::'s0. v_one v0 \<longleftrightarrow> v_being v0 \<and> \<not> v_divided v0"
    and h_individuals: "v_being v_x \<and> v_being v_y"
    and h_undivided: "\<not> v_divided v_x \<and> \<not> v_divided v_y"
    and h_distinct: "\<not> v_x = v_y"
  shows "v_one v_x \<and> v_one v_y \<and> \<not> v_x = v_y"
  by (insert assms; rule Foundations04.unity_adds_indivision; assumption)

lemma unity_adds_indivision_premise_reduction:
  assumes h_unit: "\<forall>v0::'s0. v_one v0 \<longleftrightarrow> v_being v0 \<and> \<not> v_divided v0"
  shows "(v_being v_x \<and> \<not> v_divided v_x \<longrightarrow> v_one v_x) \<and> (v_being v_y \<and> \<not>
      v_divided v_y \<longrightarrow> v_one v_y)"
  using assms by blast+

lemma unity_adds_indivision_with_reduced_premises:
  assumes h_unit: "(v_being v_x \<and> \<not> v_divided v_x \<longrightarrow> v_one v_x) \<and> (v_being v_y
      \<and> \<not> v_divided v_y \<longrightarrow> v_one v_y)"
    and h_individuals: "v_being v_x \<and> v_being v_y"
    and h_undivided: "\<not> v_divided v_x \<and> \<not> v_divided v_y"
    and h_distinct: "\<not> v_x = v_y"
  shows "v_one v_x \<and> v_one v_y \<and> \<not> v_x = v_y"
  using assms by blast

end

text \<open>DM 4.2. The original declaration is @{thm [source] Foundations04.one_signifies_undivided_being}.\<close>
context
  fixes v_being :: "'s0 \<Rightarrow> bool"
    and v_divided :: "'s0 \<Rightarrow> bool"
    and v_one :: "'s0 \<Rightarrow> bool"
    and v_emptyCaseObject :: "'s0"
begin

private lemma one_signifies_undivided_being_canonical_check:
  assumes h_account: "\<forall>v0::'s0. v_one v0 \<longleftrightarrow> v_being v0 \<and> \<not> v_divided v0"
    and h_emptyCase: "\<not> v_being v_emptyCaseObject \<and> \<not> v_divided v_emptyCaseObject"
  shows "\<not> (\<forall>v0::'s0. v_one v0 \<longleftrightarrow> \<not> v_divided v0)"
  by (insert assms; rule Foundations04.one_signifies_undivided_being; assumption)

lemma one_signifies_undivided_being_premise_reduction:
  assumes h_account: "\<forall>v0::'s0. v_one v0 \<longleftrightarrow> v_being v0 \<and> \<not> v_divided v0"
  shows "v_one v_emptyCaseObject \<longrightarrow> v_being v_emptyCaseObject"
  using assms by blast+

lemma one_signifies_undivided_being_with_reduced_premises:
  assumes h_account: "v_one v_emptyCaseObject \<longrightarrow> v_being v_emptyCaseObject"
    and h_emptyCase: "\<not> v_being v_emptyCaseObject \<and> \<not> v_divided v_emptyCaseObject"
  shows "\<not> (\<forall>v0::'s0. v_one v0 \<longleftrightarrow> \<not> v_divided v0)"
  using assms by blast

end

text \<open>DM 4.3. The original declaration is @{thm [source] Foundations04.intrinsic_and_accidental_unity}.\<close>
context
  fixes v_whole :: "'s0"
    and v_heap :: "'s0"
    and v_intrinsicallyComplete :: "'s0 \<Rightarrow> bool"
    and v_unified :: "'s0 \<Rightarrow> bool"
    and v_oneInItsOwnRight :: "'s0 \<Rightarrow> bool"
    and v_unifiedByArrangement :: "'s0 \<Rightarrow> bool"
begin

private lemma intrinsic_and_accidental_unity_canonical_check:
  assumes h_criterion: "\<forall>v0::'s0. v_oneInItsOwnRight v0 \<longleftrightarrow> v_intrinsicallyComplete v0
      \<and> v_unified v0"
    and h_composite: "v_intrinsicallyComplete v_whole \<and> v_unified v_whole"
    and h_collection: "v_unifiedByArrangement v_heap \<and> \<not> v_unified v_heap"
  shows "v_oneInItsOwnRight v_whole \<and> \<not> v_oneInItsOwnRight v_heap"
  by (insert assms; rule Foundations04.intrinsic_and_accidental_unity; assumption)

lemma intrinsic_and_accidental_unity_premise_reduction:
  assumes h_criterion: "\<forall>v0::'s0. v_oneInItsOwnRight v0 \<longleftrightarrow> v_intrinsicallyComplete v0
      \<and> v_unified v0"
    and h_collection: "v_unifiedByArrangement v_heap \<and> \<not> v_unified v_heap"
  shows "(v_intrinsicallyComplete v_whole \<and> v_unified v_whole \<longrightarrow> v_oneInItsOwnRight v_whole)
      \<and> (v_oneInItsOwnRight v_heap \<longrightarrow> v_unified v_heap)"
  and "\<not> v_unified v_heap"
  using assms by blast+

lemma intrinsic_and_accidental_unity_with_reduced_premises:
  assumes h_criterion: "(v_intrinsicallyComplete v_whole \<and> v_unified v_whole \<longrightarrow>
      v_oneInItsOwnRight v_whole) \<and> (v_oneInItsOwnRight v_heap \<longrightarrow> v_unified v_heap)"
    and h_composite: "v_intrinsicallyComplete v_whole \<and> v_unified v_whole"
    and h_collection: "\<not> v_unified v_heap"
  shows "v_oneInItsOwnRight v_whole \<and> \<not> v_oneInItsOwnRight v_heap"
  using assms by blast

end

text \<open>DM 4.5. The original declaration is @{thm [source] Foundations04.analogy_of_one}.\<close>
context
  fixes v_god :: "'s0"
    and v_creature :: "'s0"
    and v_sameSenseOfOne :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_sameSenseOfBeing :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_commonNegation :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
begin

private lemma analogy_of_one_canonical_check:
  assumes h_foundation: "\<forall>v0::'s0. \<forall>v1::'s0. v_sameSenseOfOne v0 v1 \<longrightarrow>
      v_sameSenseOfBeing v0 v1"
    and h_analogy: "\<not> v_sameSenseOfBeing v_god v_creature"
    and h_negationShared: "v_commonNegation v_god v_creature"
  shows "v_commonNegation v_god v_creature \<and> \<not> v_sameSenseOfOne v_god v_creature"
  by (insert assms; rule Foundations04.analogy_of_one; assumption)

lemma analogy_of_one_premise_reduction:
  assumes h_foundation: "\<forall>v0::'s0. \<forall>v1::'s0. v_sameSenseOfOne v0 v1 \<longrightarrow>
      v_sameSenseOfBeing v0 v1"
  shows "v_sameSenseOfOne v_god v_creature \<longrightarrow> v_sameSenseOfBeing v_god v_creature"
  using assms by blast+

lemma analogy_of_one_with_reduced_premises:
  assumes h_foundation: "v_sameSenseOfOne v_god v_creature \<longrightarrow> v_sameSenseOfBeing v_god
      v_creature"
    and h_analogy: "\<not> v_sameSenseOfBeing v_god v_creature"
    and h_negationShared: "v_commonNegation v_god v_creature"
  shows "v_commonNegation v_god v_creature \<and> \<not> v_sameSenseOfOne v_god v_creature"
  using assms by blast

end

text \<open>DM 4.7. The original declaration is @{thm [source] Foundations04.priority_of_unity}.\<close>
context
  fixes v_unity :: "'s0"
    and v_plurality :: "'s0"
    and v_division :: "'s0"
    and v_indivision :: "'s0"
    and v_presupposesInThings :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_presupposesInThought :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_ontologicallyPrior :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_priorInUnderstanding :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
begin

private lemma priority_of_unity_canonical_check:
  assumes h_unitsFirst: "v_presupposesInThings v_plurality v_unity"
    and h_negationAfter: "v_presupposesInThought v_indivision v_division"
    and h_realOrder: "\<forall>v0::'s0. \<forall>v1::'s0. v_presupposesInThings v0 v1 \<longrightarrow>
      v_ontologicallyPrior v1 v0"
    and h_cognitiveOrder: "\<forall>v0::'s0. \<forall>v1::'s0. v_presupposesInThought v0 v1 \<longrightarrow>
      v_priorInUnderstanding v1 v0"
  shows "v_ontologicallyPrior v_unity v_plurality \<and> v_priorInUnderstanding v_division v_indivision"
  by (insert assms; rule Foundations04.priority_of_unity; assumption)

lemma priority_of_unity_premise_reduction:
  assumes h_realOrder: "\<forall>v0::'s0. \<forall>v1::'s0. v_presupposesInThings v0 v1 \<longrightarrow>
      v_ontologicallyPrior v1 v0"
    and h_cognitiveOrder: "\<forall>v0::'s0. \<forall>v1::'s0. v_presupposesInThought v0 v1 \<longrightarrow>
      v_priorInUnderstanding v1 v0"
  shows "v_presupposesInThings v_plurality v_unity \<longrightarrow> v_ontologicallyPrior v_unity v_plurality"
  and "v_presupposesInThought v_indivision v_division \<longrightarrow> v_priorInUnderstanding v_division
      v_indivision"
  using assms by blast+

lemma priority_of_unity_with_reduced_premises:
  assumes h_unitsFirst: "v_presupposesInThings v_plurality v_unity"
    and h_negationAfter: "v_presupposesInThought v_indivision v_division"
    and h_realOrder: "v_presupposesInThings v_plurality v_unity \<longrightarrow> v_ontologicallyPrior v_unity
      v_plurality"
    and h_cognitiveOrder: "v_presupposesInThought v_indivision v_division \<longrightarrow>
      v_priorInUnderstanding v_division v_indivision"
  shows "v_ontologicallyPrior v_unity v_plurality \<and> v_priorInUnderstanding v_division v_indivision"
  using assms by blast

end

text \<open>DM 4.8. The original declaration is @{thm [source] Foundations04.priority_among_divisions}.\<close>
context
  fixes v_being :: "'s0 \<Rightarrow> bool"
    and v_finiteOrInfinite :: "'s0 \<Rightarrow> bool"
    and v_oneOrMany :: "'s0 \<Rightarrow> bool"
    and v_essentialDivision :: "'s0"
    and v_unityDivision :: "'s0"
    and v_beingAspect :: "'s0"
    and v_unityAspect :: "'s0"
    and v_directlyDetermines :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_firstRelativeTo :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
begin

private lemma priority_among_divisions_canonical_check:
  assumes h_essentialScope: "\<forall>v0::'s0. v_finiteOrInfinite v0 \<longleftrightarrow> v_being v0"
    and h_unityScope: "\<forall>v0::'s0. v_oneOrMany v0 \<longleftrightarrow> v_being v0"
    and h_respects: "v_directlyDetermines v_essentialDivision v_beingAspect \<and> v_directlyDetermines
      v_unityDivision v_unityAspect"
    and h_formality: "\<forall>v0::'s0. \<forall>v1::'s0. v_directlyDetermines v0 v1 \<longrightarrow>
      v_firstRelativeTo v0 v1"
  shows "(\<forall>v0::'s0. v_finiteOrInfinite v0 \<longleftrightarrow> v_oneOrMany v0) \<and> v_firstRelativeTo
      v_essentialDivision v_beingAspect \<and> v_firstRelativeTo v_unityDivision v_unityAspect"
  by (insert assms; rule Foundations04.priority_among_divisions; assumption)

lemma priority_among_divisions_premise_reduction:
  assumes h_formality: "\<forall>v0::'s0. \<forall>v1::'s0. v_directlyDetermines v0 v1 \<longrightarrow>
      v_firstRelativeTo v0 v1"
  shows "(v_directlyDetermines v_essentialDivision v_beingAspect \<longrightarrow> v_firstRelativeTo
      v_essentialDivision v_beingAspect) \<and> (v_directlyDetermines v_unityDivision v_unityAspect
      \<longrightarrow> v_firstRelativeTo v_unityDivision v_unityAspect)"
  using assms by blast+

lemma priority_among_divisions_with_reduced_premises:
  assumes h_essentialScope: "\<forall>v0::'s0. v_finiteOrInfinite v0 \<longleftrightarrow> v_being v0"
    and h_unityScope: "\<forall>v0::'s0. v_oneOrMany v0 \<longleftrightarrow> v_being v0"
    and h_respects: "v_directlyDetermines v_essentialDivision v_beingAspect \<and> v_directlyDetermines
      v_unityDivision v_unityAspect"
    and h_formality: "(v_directlyDetermines v_essentialDivision v_beingAspect \<longrightarrow>
      v_firstRelativeTo v_essentialDivision v_beingAspect) \<and> (v_directlyDetermines v_unityDivision
      v_unityAspect \<longrightarrow> v_firstRelativeTo v_unityDivision v_unityAspect)"
  shows "(\<forall>v0::'s0. v_finiteOrInfinite v0 \<longleftrightarrow> v_oneOrMany v0) \<and> v_firstRelativeTo
      v_essentialDivision v_beingAspect \<and> v_firstRelativeTo v_unityDivision v_unityAspect"
  using assms by blast

end

text \<open>DM 4.9. The original declaration is @{thm [source] Foundations04.transcendental_and_quantitative_unity}.\<close>
context
  fixes v_spirit :: "'s0"
    and v_realBeing :: "'s0 \<Rightarrow> bool"
    and v_divided :: "'s0 \<Rightarrow> bool"
    and v_one :: "'s0 \<Rightarrow> bool"
    and v_quantitative :: "'s0 \<Rightarrow> bool"
    and v_material :: "'s0 \<Rightarrow> bool"
begin

private lemma transcendental_and_quantitative_unity_canonical_check:
  assumes h_immaterialCase: "v_realBeing v_spirit \<and> \<not> v_divided v_spirit \<and> \<not> v_material
      v_spirit"
    and h_transcendental: "\<forall>v0::'s0. v_realBeing v0 \<longrightarrow> \<not> v_divided v0
      \<longrightarrow> v_one v0"
    and h_quantityRequiresBody: "\<forall>v0::'s0. v_quantitative v0 \<longrightarrow> v_material v0"
  shows "\<exists>v0::'s0. v_one v0 \<and> \<not> v_quantitative v0"
  by (insert assms; rule Foundations04.transcendental_and_quantitative_unity; assumption)

lemma transcendental_and_quantitative_unity_premise_reduction:
  assumes h_transcendental: "\<forall>v0::'s0. v_realBeing v0 \<longrightarrow> \<not> v_divided v0
      \<longrightarrow> v_one v0"
    and h_quantityRequiresBody: "\<forall>v0::'s0. v_quantitative v0 \<longrightarrow> v_material v0"
  shows "v_realBeing v_spirit \<longrightarrow> \<not> v_divided v_spirit \<longrightarrow> v_one v_spirit"
  and "v_quantitative v_spirit \<longrightarrow> v_material v_spirit"
  using assms by blast+

lemma transcendental_and_quantitative_unity_with_reduced_premises:
  assumes h_immaterialCase: "v_realBeing v_spirit \<and> \<not> v_divided v_spirit \<and> \<not> v_material
      v_spirit"
    and h_transcendental: "v_realBeing v_spirit \<longrightarrow> \<not> v_divided v_spirit \<longrightarrow>
      v_one v_spirit"
    and h_quantityRequiresBody: "v_quantitative v_spirit \<longrightarrow> v_material v_spirit"
  shows "\<exists>v0::'s0. v_one v0 \<and> \<not> v_quantitative v0"
  using assms by blast

end

text \<open>DM 5.3. The original declaration is @{thm [source] Foundations05.designated_matter}.\<close>
context
  fixes v_dimensions :: "'s0"
    and v_subject :: "'s0"
    and v_presupposes :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_constitutes :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_indicates :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
begin

private lemma designated_matter_canonical_check:
  assumes h_quantityDepends: "v_presupposes v_dimensions v_subject"
    and h_constitutivePriority: "\<forall>v0::'s0. \<forall>v1::'s0. v_constitutes v0 v1 \<longrightarrow>
      \<not> v_presupposes v0 v1"
    and h_evidenceOfIdentity: "v_indicates v_dimensions v_subject"
  shows "v_indicates v_dimensions v_subject \<and> \<not> v_constitutes v_dimensions v_subject"
  by (insert assms; rule Foundations05.designated_matter; assumption)

lemma designated_matter_premise_reduction:
  assumes h_constitutivePriority: "\<forall>v0::'s0. \<forall>v1::'s0. v_constitutes v0 v1 \<longrightarrow>
      \<not> v_presupposes v0 v1"
  shows "v_constitutes v_dimensions v_subject \<longrightarrow> \<not> v_presupposes v_dimensions v_subject"
  using assms by blast+

lemma designated_matter_with_reduced_premises:
  assumes h_quantityDepends: "v_presupposes v_dimensions v_subject"
    and h_constitutivePriority: "v_constitutes v_dimensions v_subject \<longrightarrow> \<not> v_presupposes
      v_dimensions v_subject"
    and h_evidenceOfIdentity: "v_indicates v_dimensions v_subject"
  shows "v_indicates v_dimensions v_subject \<and> \<not> v_constitutes v_dimensions v_subject"
  using assms by blast

end

text \<open>DM 5.5. The original declaration is @{thm [source] Foundations05.existence_presupposes_this_essence}.\<close>
context
  fixes v_act :: "'s0"
    and v_essence :: "'s0"
    and v_presupposes :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_constitutes :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
begin

private lemma existence_presupposes_this_essence_canonical_check:
  assumes h_distinctCase: "\<not> v_act = v_essence \<longrightarrow> v_presupposes v_act v_essence"
    and h_orderOfGround: "\<forall>v0::'s0. \<forall>v1::'s0. v_presupposes v0 v1 \<longrightarrow> \<not>
      v_constitutes v0 v1"
  shows "\<not> (\<not> v_act = v_essence \<and> v_constitutes v_act v_essence)"
  by (insert assms; rule Foundations05.existence_presupposes_this_essence; assumption)

lemma existence_presupposes_this_essence_premise_reduction:
  assumes h_orderOfGround: "\<forall>v0::'s0. \<forall>v1::'s0. v_presupposes v0 v1 \<longrightarrow> \<not>
      v_constitutes v0 v1"
  shows "v_presupposes v_act v_essence \<longrightarrow> \<not> v_constitutes v_act v_essence"
  using assms by blast+

lemma existence_presupposes_this_essence_with_reduced_premises:
  assumes h_distinctCase: "\<not> v_act = v_essence \<longrightarrow> v_presupposes v_act v_essence"
    and h_orderOfGround: "v_presupposes v_act v_essence \<longrightarrow> \<not> v_constitutes v_act v_essence"
  shows "\<not> (\<not> v_act = v_essence \<and> v_constitutes v_act v_essence)"
  using assms by blast

end

text \<open>DM 6.1. The original declaration is @{thm [source] Foundations06.formal_and_individual_unity}.\<close>
context
  fixes v_peter :: "'s0"
    and v_paul :: "'s0"
    and v_natureOf :: "'s0 \<Rightarrow> 's1"
    and v_unityOfInstantiatedNature :: "'s0 \<Rightarrow> 's1"
    and v_bearer :: "'s1 \<Rightarrow> 's0"
begin

private lemma formal_and_individual_unity_canonical_check:
  assumes h_distinctIndividuals: "\<not> v_peter = v_paul"
    and h_inItsBearer: "\<forall>v0::'s0. v_bearer (v_natureOf v0) = v0"
    and h_unityFollowsNature: "\<forall>v0::'s0. \<forall>v1::'s0. v_unityOfInstantiatedNature v0 =
      v_unityOfInstantiatedNature v1 \<longrightarrow> v_natureOf v0 = v_natureOf v1"
  shows "\<not> v_unityOfInstantiatedNature v_peter = v_unityOfInstantiatedNature v_paul"
  by (insert assms; rule Foundations06.formal_and_individual_unity; assumption)

lemma formal_and_individual_unity_premise_reduction:
  assumes h_inItsBearer: "\<forall>v0::'s0. v_bearer (v_natureOf v0) = v0"
    and h_unityFollowsNature: "\<forall>v0::'s0. \<forall>v1::'s0. v_unityOfInstantiatedNature v0 =
      v_unityOfInstantiatedNature v1 \<longrightarrow> v_natureOf v0 = v_natureOf v1"
  shows "v_bearer (v_natureOf v_paul) = v_paul \<and> v_bearer (v_natureOf v_peter) = v_peter"
  and "v_unityOfInstantiatedNature v_peter = v_unityOfInstantiatedNature v_paul \<longrightarrow> v_natureOf
      v_peter = v_natureOf v_paul"
  using assms by blast+

lemma formal_and_individual_unity_with_reduced_premises:
  assumes h_distinctIndividuals: "\<not> v_peter = v_paul"
    and h_inItsBearer: "v_bearer (v_natureOf v_paul) = v_paul \<and> v_bearer (v_natureOf v_peter) = v_peter"
    and h_unityFollowsNature: "v_unityOfInstantiatedNature v_peter = v_unityOfInstantiatedNature v_paul
      \<longrightarrow> v_natureOf v_peter = v_natureOf v_paul"
  shows "\<not> v_unityOfInstantiatedNature v_peter = v_unityOfInstantiatedNature v_paul"
  using assms by metis

end

text \<open>DM 6.3. The original declaration is @{thm [source] Foundations06.no_separate_unity_of_precision}.\<close>
context
  fixes v_humanNature :: "'s0"
    and v_peter :: "'s0"
    and v_instantiates :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_abstractByItsOwnNature :: "'s0 \<Rightarrow> bool"
    and v_abstractedFromIndividuals :: "'s0 \<Rightarrow> bool"
begin

private lemma no_separate_unity_of_precision_canonical_check:
  assumes h_instantiation: "v_instantiates v_peter v_humanNature"
    and h_inheritance: "\<forall>v0::'s0. \<forall>v1::'s0. v_instantiates v0 v1 \<longrightarrow>
      v_abstractByItsOwnNature v1 \<longrightarrow> v_abstractedFromIndividuals v0"
    and h_contraction: "\<not> v_abstractedFromIndividuals v_peter"
  shows "\<not> v_abstractByItsOwnNature v_humanNature"
  by (insert assms; rule Foundations06.no_separate_unity_of_precision; assumption)

lemma no_separate_unity_of_precision_premise_reduction:
  assumes h_inheritance: "\<forall>v0::'s0. \<forall>v1::'s0. v_instantiates v0 v1 \<longrightarrow>
      v_abstractByItsOwnNature v1 \<longrightarrow> v_abstractedFromIndividuals v0"
  shows "v_instantiates v_peter v_humanNature \<longrightarrow> v_abstractByItsOwnNature v_humanNature
      \<longrightarrow> v_abstractedFromIndividuals v_peter"
  using assms by blast+

lemma no_separate_unity_of_precision_with_reduced_premises:
  assumes h_instantiation: "v_instantiates v_peter v_humanNature"
    and h_inheritance: "v_instantiates v_peter v_humanNature \<longrightarrow> v_abstractByItsOwnNature
      v_humanNature \<longrightarrow> v_abstractedFromIndividuals v_peter"
    and h_contraction: "\<not> v_abstractedFromIndividuals v_peter"
  shows "\<not> v_abstractByItsOwnNature v_humanNature"
  using assms by blast

end

text \<open>DM 6.4. The original declaration is @{thm [source] Foundations06.aptitude_for_many}.\<close>
context
  fixes v_nature :: "'s0"
    and v_abstracted :: "'s0 \<Rightarrow> bool"
    and v_grounded :: "'s0 \<Rightarrow> bool"
    and v_individuallyDeterminate :: "'s0 \<Rightarrow> bool"
    and v_hasGeneralApplication :: "'s0 \<Rightarrow> bool"
begin

private lemma aptitude_for_many_canonical_check:
  assumes h_commonAccount: "\<forall>v0::'s0. v_hasGeneralApplication v0 \<longleftrightarrow> v_abstracted v0
      \<and> v_grounded v0"
    and h_individual: "\<forall>v0::'s0. v_individuallyDeterminate v0 \<longrightarrow> \<not> v_abstracted v0"
    and h_foundation: "v_grounded v_nature"
  shows "(v_abstracted v_nature \<longrightarrow> v_hasGeneralApplication v_nature) \<and>
      (v_individuallyDeterminate v_nature \<longrightarrow> \<not> v_hasGeneralApplication v_nature)"
  by (insert assms; rule Foundations06.aptitude_for_many; assumption)

lemma aptitude_for_many_premise_reduction:
  assumes h_commonAccount: "\<forall>v0::'s0. v_hasGeneralApplication v0 \<longleftrightarrow> v_abstracted v0
      \<and> v_grounded v0"
    and h_individual: "\<forall>v0::'s0. v_individuallyDeterminate v0 \<longrightarrow> \<not> v_abstracted v0"
  shows "v_hasGeneralApplication v_nature \<longleftrightarrow> v_abstracted v_nature \<and> v_grounded
      v_nature"
  and "v_individuallyDeterminate v_nature \<longrightarrow> \<not> v_abstracted v_nature"
  using assms by blast+

lemma aptitude_for_many_with_reduced_premises:
  assumes h_commonAccount: "v_hasGeneralApplication v_nature \<longleftrightarrow> v_abstracted v_nature \<and>
      v_grounded v_nature"
    and h_individual: "v_individuallyDeterminate v_nature \<longrightarrow> \<not> v_abstracted v_nature"
    and h_foundation: "v_grounded v_nature"
  shows "(v_abstracted v_nature \<longrightarrow> v_hasGeneralApplication v_nature) \<and>
      (v_individuallyDeterminate v_nature \<longrightarrow> \<not> v_hasGeneralApplication v_nature)"
  using assms by blast

end

text \<open>DM 6.5. The original declaration is @{thm [source] Foundations06.universal_from_real_similarity}.\<close>
context
  fixes v_peter :: "'s0"
    and v_paul :: "'s0"
    and v_humanity :: "'s1"
    and v_resembles :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_abstractsAs :: "'s0 \<Rightarrow> 's1 \<Rightarrow> bool"
    and v_predicableOf :: "'s1 \<Rightarrow> 's0 \<Rightarrow> bool"
begin

private lemma universal_from_real_similarity_canonical_check:
  assumes h_similarity: "v_resembles v_peter v_paul"
    and h_abstraction: "v_resembles v_peter v_paul \<longrightarrow> v_abstractsAs v_peter v_humanity \<and>
      v_abstractsAs v_paul v_humanity"
    and h_predication: "\<forall>v0::'s0. \<forall>v1::'s1. v_abstractsAs v0 v1 \<longrightarrow> v_predicableOf
      v1 v0"
  shows "\<exists>v0::'s1. v_predicableOf v0 v_peter \<and> v_predicableOf v0 v_paul"
  by (insert assms; rule Foundations06.universal_from_real_similarity; assumption)

lemma universal_from_real_similarity_premise_reduction:
  assumes h_predication: "\<forall>v0::'s0. \<forall>v1::'s1. v_abstractsAs v0 v1 \<longrightarrow>
      v_predicableOf v1 v0"
  shows "(v_abstractsAs v_peter v_humanity \<longrightarrow> v_predicableOf v_humanity v_peter) \<and>
      (v_abstractsAs v_paul v_humanity \<longrightarrow> v_predicableOf v_humanity v_paul)"
  using assms by blast+

lemma universal_from_real_similarity_with_reduced_premises:
  assumes h_similarity: "v_resembles v_peter v_paul"
    and h_abstraction: "v_resembles v_peter v_paul \<longrightarrow> v_abstractsAs v_peter v_humanity \<and>
      v_abstractsAs v_paul v_humanity"
    and h_predication: "(v_abstractsAs v_peter v_humanity \<longrightarrow> v_predicableOf v_humanity v_peter)
      \<and> (v_abstractsAs v_paul v_humanity \<longrightarrow> v_predicableOf v_humanity v_paul)"
  shows "\<exists>v0::'s1. v_predicableOf v0 v_peter \<and> v_predicableOf v0 v_paul"
  using assms by blast

end

text \<open>DM 6.6. The original declaration is @{thm [source] Foundations06.abstraction_and_comparison}.\<close>
context
  fixes v_directAct :: "'s0"
    and v_abstracts :: "'s0 \<Rightarrow> bool"
    and v_compares :: "'s0 \<Rightarrow> bool"
    and v_commonContent :: "'s0 \<Rightarrow> bool"
    and v_explicitRelation :: "'s0 \<Rightarrow> bool"
begin

private lemma abstraction_and_comparison_canonical_check:
  assumes h_abstraction: "\<forall>v0::'s0. v_abstracts v0 \<longrightarrow> v_commonContent v0"
    and h_reflection: "\<forall>v0::'s0. v_explicitRelation v0 \<longrightarrow> v_compares v0"
    and h_directOnly: "v_abstracts v_directAct \<and> \<not> v_compares v_directAct"
  shows "v_commonContent v_directAct \<and> \<not> v_explicitRelation v_directAct"
  by (insert assms; rule Foundations06.abstraction_and_comparison; assumption)

lemma abstraction_and_comparison_premise_reduction:
  assumes h_abstraction: "\<forall>v0::'s0. v_abstracts v0 \<longrightarrow> v_commonContent v0"
    and h_reflection: "\<forall>v0::'s0. v_explicitRelation v0 \<longrightarrow> v_compares v0"
  shows "v_abstracts v_directAct \<longrightarrow> v_commonContent v_directAct"
  and "v_explicitRelation v_directAct \<longrightarrow> v_compares v_directAct"
  using assms by blast+

lemma abstraction_and_comparison_with_reduced_premises:
  assumes h_abstraction: "v_abstracts v_directAct \<longrightarrow> v_commonContent v_directAct"
    and h_reflection: "v_explicitRelation v_directAct \<longrightarrow> v_compares v_directAct"
    and h_directOnly: "v_abstracts v_directAct \<and> \<not> v_compares v_directAct"
  shows "v_commonContent v_directAct \<and> \<not> v_explicitRelation v_directAct"
  using assms by blast

end

text \<open>DM 6.7. The original declaration is @{thm [source] Foundations06.nature_and_its_universality}.\<close>
context
  fixes v_humanity :: "'s0"
    and v_relation :: "'s0"
    and v_realizedInAnIndividual :: "'s0 \<Rightarrow> bool"
    and v_bodily :: "'s0 \<Rightarrow> bool"
    and v_foundedOnComparison :: "'s0 \<Rightarrow> bool"
    and v_realRelation :: "'s0 \<Rightarrow> bool"
begin

private lemma nature_and_its_universality_canonical_check:
  assumes h_embodied: "v_realizedInAnIndividual v_humanity"
    and h_body: "v_realizedInAnIndividual v_humanity \<longrightarrow> v_bodily v_humanity"
    and h_comparison: "v_foundedOnComparison v_relation"
    and h_mentalRelation: "\<forall>v0::'s0. v_foundedOnComparison v0 \<longrightarrow> \<not> v_realRelation
      v0"
  shows "v_bodily v_humanity \<and> \<not> v_realRelation v_relation"
  by (insert assms; rule Foundations06.nature_and_its_universality; assumption)

lemma nature_and_its_universality_premise_reduction:
  assumes h_mentalRelation: "\<forall>v0::'s0. v_foundedOnComparison v0 \<longrightarrow> \<not> v_realRelation
      v0"
  shows "v_foundedOnComparison v_relation \<longrightarrow> \<not> v_realRelation v_relation"
  using assms by blast+

lemma nature_and_its_universality_with_reduced_premises:
  assumes h_embodied: "v_realizedInAnIndividual v_humanity"
    and h_body: "v_realizedInAnIndividual v_humanity \<longrightarrow> v_bodily v_humanity"
    and h_comparison: "v_foundedOnComparison v_relation"
    and h_mentalRelation: "v_foundedOnComparison v_relation \<longrightarrow> \<not> v_realRelation v_relation"
  shows "v_bodily v_humanity \<and> \<not> v_realRelation v_relation"
  using assms by blast

end

text \<open>DM 6.11. The original declaration is @{thm [source] Foundations06.foundation_of_genus_and_difference}.\<close>
context
  fixes v_angel :: "'s0"
    and v_finite :: "'s0 \<Rightarrow> bool"
    and v_hasMatter :: "'s0 \<Rightarrow> bool"
    and v_sharesGrade :: "'s0 \<Rightarrow> bool"
    and v_determinableByDifference :: "'s0 \<Rightarrow> bool"
begin

private lemma foundation_of_genus_and_difference_canonical_check:
  assumes h_immaterial: "v_finite v_angel \<and> \<not> v_hasMatter v_angel"
    and h_commonGrade: "v_sharesGrade v_angel"
    and h_conceptualComposition: "\<forall>v0::'s0. v_finite v0 \<longrightarrow> v_sharesGrade v0
      \<longrightarrow> v_determinableByDifference v0"
  shows "\<exists>v0::'s0. v_determinableByDifference v0 \<and> \<not> v_hasMatter v0"
  by (insert assms; rule Foundations06.foundation_of_genus_and_difference; assumption)

lemma foundation_of_genus_and_difference_premise_reduction:
  assumes h_conceptualComposition: "\<forall>v0::'s0. v_finite v0 \<longrightarrow> v_sharesGrade v0
      \<longrightarrow> v_determinableByDifference v0"
  shows "v_finite v_angel \<longrightarrow> v_sharesGrade v_angel \<longrightarrow> v_determinableByDifference
      v_angel"
  using assms by blast+

lemma foundation_of_genus_and_difference_with_reduced_premises:
  assumes h_immaterial: "v_finite v_angel \<and> \<not> v_hasMatter v_angel"
    and h_commonGrade: "v_sharesGrade v_angel"
    and h_conceptualComposition: "v_finite v_angel \<longrightarrow> v_sharesGrade v_angel \<longrightarrow>
      v_determinableByDifference v_angel"
  shows "\<exists>v0::'s0. v_determinableByDifference v0 \<and> \<not> v_hasMatter v0"
  using assms by blast

end

text \<open>DM 7.1. The original declaration is @{thm [source] Foundations07.a_mode_is_distinct_from_its_bearer}.\<close>
context
  fixes v_quantity :: "'s0"
    and v_inherence :: "'s0"
    and v_persists :: "'s0 \<Rightarrow> bool"
    and v_existsInItsOwnRight :: "'s0 \<Rightarrow> bool"
    and v_mode :: "'s0 \<Rightarrow> bool"
begin

private lemma a_mode_is_distinct_from_its_bearer_canonical_check:
  assumes h_separation: "v_persists v_quantity \<and> \<not> v_persists v_inherence"
    and h_asMode: "v_mode v_inherence"
    and h_dependence: "\<forall>v0::'s0. v_mode v0 \<longrightarrow> \<not> v_existsInItsOwnRight v0"
  shows "\<not> v_inherence = v_quantity \<and> \<not> v_existsInItsOwnRight v_inherence"
  by (insert assms; rule Foundations07.a_mode_is_distinct_from_its_bearer; assumption)

lemma a_mode_is_distinct_from_its_bearer_premise_reduction:
  assumes h_dependence: "\<forall>v0::'s0. v_mode v0 \<longrightarrow> \<not> v_existsInItsOwnRight v0"
  shows "v_mode v_inherence \<longrightarrow> \<not> v_existsInItsOwnRight v_inherence"
  using assms by blast+

lemma a_mode_is_distinct_from_its_bearer_with_reduced_premises:
  assumes h_separation: "v_persists v_quantity \<and> \<not> v_persists v_inherence"
    and h_asMode: "v_mode v_inherence"
    and h_dependence: "v_mode v_inherence \<longrightarrow> \<not> v_existsInItsOwnRight v_inherence"
  shows "\<not> v_inherence = v_quantity \<and> \<not> v_existsInItsOwnRight v_inherence"
  using assms by blast

end

text \<open>DM 8.2. The original declaration is @{thm [source] Foundations08.truth_connotes_the_object}.\<close>
context
  fixes v_atFirst :: "'s0"
    and v_atSecond :: "'s0"
    and v_intrinsicCharacter :: "'s0 \<Rightarrow> 's1"
    and v_objectIsAsRepresented :: "'s0 \<Rightarrow> bool"
    and v_trueJudgment :: "'s0 \<Rightarrow> bool"
begin

private lemma truth_connotes_the_object_canonical_check:
  assumes h_sameAct: "v_intrinsicCharacter v_atFirst = v_intrinsicCharacter v_atSecond"
    and h_change: "v_objectIsAsRepresented v_atFirst \<and> \<not> v_objectIsAsRepresented v_atSecond"
    and h_truthCondition: "\<forall>v0::'s0. v_trueJudgment v0 \<longleftrightarrow> v_objectIsAsRepresented v0"
  shows "\<not> (\<forall>v0::'s0. \<forall>v1::'s0. v_intrinsicCharacter v0 = v_intrinsicCharacter v1
      \<longrightarrow> v_trueJudgment v0 \<longleftrightarrow> v_trueJudgment v1)"
  by (insert assms; rule Foundations08.truth_connotes_the_object; assumption)

lemma truth_connotes_the_object_premise_reduction:
  assumes h_truthCondition: "\<forall>v0::'s0. v_trueJudgment v0 \<longleftrightarrow> v_objectIsAsRepresented
      v0"
  shows "(v_objectIsAsRepresented v_atFirst \<longrightarrow> v_trueJudgment v_atFirst) \<and> (v_trueJudgment
      v_atSecond \<longrightarrow> v_objectIsAsRepresented v_atSecond)"
  using assms by blast+

lemma truth_connotes_the_object_with_reduced_premises:
  assumes h_sameAct: "v_intrinsicCharacter v_atFirst = v_intrinsicCharacter v_atSecond"
    and h_change: "v_objectIsAsRepresented v_atFirst \<and> \<not> v_objectIsAsRepresented v_atSecond"
    and h_truthCondition: "(v_objectIsAsRepresented v_atFirst \<longrightarrow> v_trueJudgment v_atFirst) \<and>
      (v_trueJudgment v_atSecond \<longrightarrow> v_objectIsAsRepresented v_atSecond)"
  shows "\<not> (\<forall>v0::'s0. \<forall>v1::'s0. v_intrinsicCharacter v0 = v_intrinsicCharacter v1
      \<longrightarrow> v_trueJudgment v0 \<longleftrightarrow> v_trueJudgment v1)"
  using assms by metis

end

text \<open>DM 8.3. The original declaration is @{thm [source] Foundations08.simple_and_complex_truth}.\<close>
context
  fixes v_nonassertiveThought :: "'s0"
    and v_judgmentAct :: "'s0"
    and v_faithful :: "'s0 \<Rightarrow> bool"
    and v_asserts :: "'s0 \<Rightarrow> bool"
    and v_correctRepresentation :: "'s0 \<Rightarrow> bool"
    and v_trueAsAssertion :: "'s0 \<Rightarrow> bool"
begin

private lemma simple_and_complex_truth_canonical_check:
  assumes h_instances: "v_faithful v_nonassertiveThought \<and> \<not> v_asserts v_nonassertiveThought \<and>
      v_faithful v_judgmentAct \<and> v_asserts v_judgmentAct"
    and h_representation: "\<forall>v0::'s0. v_faithful v0 \<longrightarrow> v_correctRepresentation v0"
    and h_judgmental: "\<forall>v0::'s0. v_trueAsAssertion v0 \<longleftrightarrow> v_faithful v0 \<and>
      v_asserts v0"
  shows "v_correctRepresentation v_nonassertiveThought \<and> \<not> v_trueAsAssertion v_nonassertiveThought
      \<and> v_trueAsAssertion v_judgmentAct"
  by (insert assms; rule Foundations08.simple_and_complex_truth; assumption)

lemma simple_and_complex_truth_premise_reduction:
  assumes h_representation: "\<forall>v0::'s0. v_faithful v0 \<longrightarrow> v_correctRepresentation v0"
    and h_judgmental: "\<forall>v0::'s0. v_trueAsAssertion v0 \<longleftrightarrow> v_faithful v0 \<and>
      v_asserts v0"
  shows "v_faithful v_nonassertiveThought \<longrightarrow> v_correctRepresentation v_nonassertiveThought"
  and "(v_trueAsAssertion v_nonassertiveThought \<longrightarrow> v_asserts v_nonassertiveThought) \<and>
      (v_faithful v_judgmentAct \<and> v_asserts v_judgmentAct \<longrightarrow> v_trueAsAssertion
      v_judgmentAct)"
  using assms by blast+

lemma simple_and_complex_truth_with_reduced_premises:
  assumes h_instances: "v_faithful v_nonassertiveThought \<and> \<not> v_asserts v_nonassertiveThought \<and>
      v_faithful v_judgmentAct \<and> v_asserts v_judgmentAct"
    and h_representation: "v_faithful v_nonassertiveThought \<longrightarrow> v_correctRepresentation
      v_nonassertiveThought"
    and h_judgmental: "(v_trueAsAssertion v_nonassertiveThought \<longrightarrow> v_asserts
      v_nonassertiveThought) \<and> (v_faithful v_judgmentAct \<and> v_asserts v_judgmentAct \<longrightarrow>
      v_trueAsAssertion v_judgmentAct)"
  shows "v_correctRepresentation v_nonassertiveThought \<and> \<not> v_trueAsAssertion v_nonassertiveThought
      \<and> v_trueAsAssertion v_judgmentAct"
  using assms by blast

end

text \<open>DM 8.4. The original declaration is @{thm [source] Foundations08.truth_requires_judgment}.\<close>
context
  fixes v_entertaining :: "'s0"
    and v_hasJudgment :: "'s0 \<Rightarrow> bool"
    and v_judgesTruly :: "'s0 \<Rightarrow> bool"
    and v_falseJudgment :: "'s0 \<Rightarrow> bool"
begin

private lemma truth_requires_judgment_canonical_check:
  assumes h_suspension: "\<not> v_hasJudgment v_entertaining"
    and h_truthRequiresJudgment: "\<forall>v0::'s0. v_judgesTruly v0 \<longrightarrow> v_hasJudgment v0"
    and h_errorRequiresAct: "\<forall>v0::'s0. v_falseJudgment v0 \<longrightarrow> v_hasJudgment v0"
  shows "\<not> v_judgesTruly v_entertaining \<and> \<not> v_falseJudgment v_entertaining"
  by (insert assms; rule Foundations08.truth_requires_judgment; assumption)

lemma truth_requires_judgment_premise_reduction:
  assumes h_truthRequiresJudgment: "\<forall>v0::'s0. v_judgesTruly v0 \<longrightarrow> v_hasJudgment v0"
    and h_errorRequiresAct: "\<forall>v0::'s0. v_falseJudgment v0 \<longrightarrow> v_hasJudgment v0"
  shows "v_judgesTruly v_entertaining \<longrightarrow> v_hasJudgment v_entertaining"
  and "v_falseJudgment v_entertaining \<longrightarrow> v_hasJudgment v_entertaining"
  using assms by blast+

lemma truth_requires_judgment_with_reduced_premises:
  assumes h_suspension: "\<not> v_hasJudgment v_entertaining"
    and h_truthRequiresJudgment: "v_judgesTruly v_entertaining \<longrightarrow> v_hasJudgment v_entertaining"
    and h_errorRequiresAct: "v_falseJudgment v_entertaining \<longrightarrow> v_hasJudgment v_entertaining"
  shows "\<not> v_judgesTruly v_entertaining \<and> \<not> v_falseJudgment v_entertaining"
  using assms by blast

end

text \<open>DM 8.5. The original declaration is @{thm [source] Foundations08.practical_truth_and_exemplar}.\<close>
context
  fixes v_plan :: "'s0"
    and v_house :: "'s0"
    and v_represents :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_isDesignFor :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_assessedAgainstObject :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_assessedAgainstDesign :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
begin

private lemma practical_truth_and_exemplar_canonical_check:
  assumes h_art: "v_represents v_plan v_house \<and> v_isDesignFor v_plan v_house"
    and h_cognitiveMeasure: "\<forall>v0::'s0. \<forall>v1::'s0. v_represents v0 v1 \<longrightarrow>
      v_assessedAgainstObject v0 v1"
    and h_productiveMeasure: "\<forall>v0::'s0. \<forall>v1::'s0. v_isDesignFor v0 v1 \<longrightarrow>
      v_assessedAgainstDesign v1 v0"
  shows "v_assessedAgainstObject v_plan v_house \<and> v_assessedAgainstDesign v_house v_plan"
  by (insert assms; rule Foundations08.practical_truth_and_exemplar; assumption)

lemma practical_truth_and_exemplar_premise_reduction:
  assumes h_cognitiveMeasure: "\<forall>v0::'s0. \<forall>v1::'s0. v_represents v0 v1 \<longrightarrow>
      v_assessedAgainstObject v0 v1"
    and h_productiveMeasure: "\<forall>v0::'s0. \<forall>v1::'s0. v_isDesignFor v0 v1 \<longrightarrow>
      v_assessedAgainstDesign v1 v0"
  shows "v_represents v_plan v_house \<longrightarrow> v_assessedAgainstObject v_plan v_house"
  and "v_isDesignFor v_plan v_house \<longrightarrow> v_assessedAgainstDesign v_house v_plan"
  using assms by blast+

lemma practical_truth_and_exemplar_with_reduced_premises:
  assumes h_art: "v_represents v_plan v_house \<and> v_isDesignFor v_plan v_house"
    and h_cognitiveMeasure: "v_represents v_plan v_house \<longrightarrow> v_assessedAgainstObject v_plan
      v_house"
    and h_productiveMeasure: "v_isDesignFor v_plan v_house \<longrightarrow> v_assessedAgainstDesign v_house
      v_plan"
  shows "v_assessedAgainstObject v_plan v_house \<and> v_assessedAgainstDesign v_house v_plan"
  using assms by blast

end

text \<open>DM 8.6. The original declaration is @{thm [source] Foundations08.truth_belongs_equally_to_denial}.\<close>
context
  fixes v_s :: "'s0"
    and v_predicateHolds :: "'s0 \<Rightarrow> bool"
    and v_trueAffirmation :: "'s0 \<Rightarrow> bool"
    and v_trueDenial :: "'s0 \<Rightarrow> bool"
begin

private lemma truth_belongs_equally_to_denial_canonical_check:
  assumes h_affirming: "\<forall>v0::'s0. v_trueAffirmation v0 \<longleftrightarrow> v_predicateHolds v0"
    and h_denying: "\<forall>v0::'s0. v_trueDenial v0 \<longleftrightarrow> \<not> v_predicateHolds v0"
  shows "v_trueDenial v_s \<longleftrightarrow> \<not> v_trueAffirmation v_s"
  by (insert assms; rule Foundations08.truth_belongs_equally_to_denial; assumption)

lemma truth_belongs_equally_to_denial_premise_reduction:
  assumes h_affirming: "\<forall>v0::'s0. v_trueAffirmation v0 \<longleftrightarrow> v_predicateHolds v0"
    and h_denying: "\<forall>v0::'s0. v_trueDenial v0 \<longleftrightarrow> \<not> v_predicateHolds v0"
  shows "v_trueAffirmation v_s \<longleftrightarrow> v_predicateHolds v_s"
  and "v_trueDenial v_s \<longleftrightarrow> \<not> v_predicateHolds v_s"
  using assms by blast+

lemma truth_belongs_equally_to_denial_with_reduced_premises:
  assumes h_affirming: "v_trueAffirmation v_s \<longleftrightarrow> v_predicateHolds v_s"
    and h_denying: "v_trueDenial v_s \<longleftrightarrow> \<not> v_predicateHolds v_s"
  shows "v_trueDenial v_s \<longleftrightarrow> \<not> v_trueAffirmation v_s"
  using assms by blast

end

text \<open>DM 8.8. The original declaration is @{thm [source] Foundations08.two_senses_of_truth}.\<close>
context
  fixes v_judgmentAct :: "'s0"
    and v_realAct :: "'s0 \<Rightarrow> bool"
    and v_trueThing :: "'s0 \<Rightarrow> bool"
    and v_judgesTruly :: "'s0 \<Rightarrow> bool"
    and v_agrees :: "'s0 \<Rightarrow> bool"
begin

private lemma two_senses_of_truth_canonical_check:
  assumes h_realJudgment: "v_realAct v_judgmentAct"
    and h_entityTruth: "\<forall>v0::'s0. v_realAct v0 \<longrightarrow> v_trueThing v0"
    and h_discordance: "\<not> v_agrees v_judgmentAct"
    and h_cognitiveTruth: "\<forall>v0::'s0. v_judgesTruly v0 \<longrightarrow> v_agrees v0"
  shows "\<exists>v0::'s0. v_trueThing v0 \<and> \<not> v_judgesTruly v0"
  by (insert assms; rule Foundations08.two_senses_of_truth; assumption)

lemma two_senses_of_truth_premise_reduction:
  assumes h_entityTruth: "\<forall>v0::'s0. v_realAct v0 \<longrightarrow> v_trueThing v0"
    and h_cognitiveTruth: "\<forall>v0::'s0. v_judgesTruly v0 \<longrightarrow> v_agrees v0"
  shows "v_realAct v_judgmentAct \<longrightarrow> v_trueThing v_judgmentAct"
  and "v_judgesTruly v_judgmentAct \<longrightarrow> v_agrees v_judgmentAct"
  using assms by blast+

lemma two_senses_of_truth_with_reduced_premises:
  assumes h_realJudgment: "v_realAct v_judgmentAct"
    and h_entityTruth: "v_realAct v_judgmentAct \<longrightarrow> v_trueThing v_judgmentAct"
    and h_discordance: "\<not> v_agrees v_judgmentAct"
    and h_cognitiveTruth: "v_judgesTruly v_judgmentAct \<longrightarrow> v_agrees v_judgmentAct"
  shows "\<exists>v0::'s0. v_trueThing v0 \<and> \<not> v_judgesTruly v0"
  using assms by blast

end

text \<open>DM 9.1. The original declaration is @{thm [source] Foundations09.falsity_in_judgment}.\<close>
context
  fixes v_assertion :: "'s0"
    and v_appearance :: "'s0"
    and v_asserts :: "'s0 \<Rightarrow> bool"
    and v_agrees :: "'s0 \<Rightarrow> bool"
    and v_isFalseJudgment :: "'s0 \<Rightarrow> bool"
begin

private lemma falsity_in_judgment_canonical_check:
  assumes h_account: "\<forall>v0::'s0. v_isFalseJudgment v0 \<longleftrightarrow> v_asserts v0 \<and> \<not>
      v_agrees v0"
    and h_inaccurateAssertion: "v_asserts v_assertion \<and> \<not> v_agrees v_assertion"
    and h_mereAppearance: "\<not> v_asserts v_appearance"
  shows "v_isFalseJudgment v_assertion \<and> \<not> v_isFalseJudgment v_appearance"
  by (insert assms; rule Foundations09.falsity_in_judgment; assumption)

lemma falsity_in_judgment_premise_reduction:
  assumes h_account: "\<forall>v0::'s0. v_isFalseJudgment v0 \<longleftrightarrow> v_asserts v0 \<and> \<not>
      v_agrees v0"
  shows "(v_asserts v_assertion \<and> \<not> v_agrees v_assertion \<longrightarrow> v_isFalseJudgment
      v_assertion) \<and> (v_isFalseJudgment v_appearance \<longrightarrow> v_asserts v_appearance)"
  using assms by blast+

lemma falsity_in_judgment_with_reduced_premises:
  assumes h_account: "(v_asserts v_assertion \<and> \<not> v_agrees v_assertion \<longrightarrow>
      v_isFalseJudgment v_assertion) \<and> (v_isFalseJudgment v_appearance \<longrightarrow> v_asserts
      v_appearance)"
    and h_inaccurateAssertion: "v_asserts v_assertion \<and> \<not> v_agrees v_assertion"
    and h_mereAppearance: "\<not> v_asserts v_appearance"
  shows "v_isFalseJudgment v_assertion \<and> \<not> v_isFalseJudgment v_appearance"
  using assms by blast

end

text \<open>DM 9.3. The original declaration is @{thm [source] Foundations09.disproportion_in_knowing}.\<close>
context
  fixes v_higher :: "'s0"
    and v_lower :: "'s0"
    and v_exceedsCapacity :: "'s0 \<Rightarrow> bool"
    and v_tooIndeterminate :: "'s0 \<Rightarrow> bool"
    and v_disproportion :: "'s0 \<Rightarrow> bool"
    and v_hardForUs :: "'s0 \<Rightarrow> bool"
begin

private lemma disproportion_in_knowing_canonical_check:
  assumes h_casesInQuestion: "v_exceedsCapacity v_higher \<and> v_tooIndeterminate v_lower"
    and h_excess: "\<forall>v0::'s0. v_exceedsCapacity v0 \<longrightarrow> v_disproportion v0"
    and h_defect: "\<forall>v0::'s0. v_tooIndeterminate v0 \<longrightarrow> v_disproportion v0"
    and h_difficulty: "\<forall>v0::'s0. v_disproportion v0 \<longrightarrow> v_hardForUs v0"
  shows "v_hardForUs v_higher \<and> v_hardForUs v_lower"
  by (insert assms; rule Foundations09.disproportion_in_knowing; assumption)

lemma disproportion_in_knowing_premise_reduction:
  assumes h_excess: "\<forall>v0::'s0. v_exceedsCapacity v0 \<longrightarrow> v_disproportion v0"
    and h_defect: "\<forall>v0::'s0. v_tooIndeterminate v0 \<longrightarrow> v_disproportion v0"
    and h_difficulty: "\<forall>v0::'s0. v_disproportion v0 \<longrightarrow> v_hardForUs v0"
  shows "v_exceedsCapacity v_higher \<longrightarrow> v_disproportion v_higher"
  and "v_tooIndeterminate v_lower \<longrightarrow> v_disproportion v_lower"
  and "(v_disproportion v_higher \<longrightarrow> v_hardForUs v_higher) \<and> (v_disproportion v_lower
      \<longrightarrow> v_hardForUs v_lower)"
  using assms by blast+

lemma disproportion_in_knowing_with_reduced_premises:
  assumes h_casesInQuestion: "v_exceedsCapacity v_higher \<and> v_tooIndeterminate v_lower"
    and h_excess: "v_exceedsCapacity v_higher \<longrightarrow> v_disproportion v_higher"
    and h_defect: "v_tooIndeterminate v_lower \<longrightarrow> v_disproportion v_lower"
    and h_difficulty: "(v_disproportion v_higher \<longrightarrow> v_hardForUs v_higher) \<and> (v_disproportion
      v_lower \<longrightarrow> v_hardForUs v_lower)"
  shows "v_hardForUs v_higher \<and> v_hardForUs v_lower"
  using assms by blast

end

text \<open>DM 10.1. The original declaration is @{thm [source] Foundations10.suitability_and_appetibility}.\<close>
context
  fixes v_perfection :: "'s0"
    and v_bearer :: "'s0"
    and v_suitable :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_goodFor :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_desirableFor :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_isDesiredBy :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
begin

private lemma suitability_and_appetibility_canonical_check:
  assumes h_fitting: "v_suitable v_perfection v_bearer"
    and h_goodness: "\<forall>v0::'s0. \<forall>v1::'s0. v_goodFor v0 v1 \<longleftrightarrow> v_suitable v0 v1"
    and h_suitabilityMakesDesirable: "\<forall>v0::'s0. \<forall>v1::'s0. v_suitable v0 v1 \<longrightarrow>
      v_desirableFor v0 v1"
    and h_withoutDesire: "\<not> v_isDesiredBy v_perfection v_bearer"
  shows "v_goodFor v_perfection v_bearer \<and> v_desirableFor v_perfection v_bearer \<and> \<not> v_isDesiredBy
      v_perfection v_bearer"
  by (insert assms; rule Foundations10.suitability_and_appetibility; assumption)

lemma suitability_and_appetibility_premise_reduction:
  assumes h_goodness: "\<forall>v0::'s0. \<forall>v1::'s0. v_goodFor v0 v1 \<longleftrightarrow> v_suitable v0
      v1"
    and h_suitabilityMakesDesirable: "\<forall>v0::'s0. \<forall>v1::'s0. v_suitable v0 v1 \<longrightarrow>
      v_desirableFor v0 v1"
  shows "v_suitable v_perfection v_bearer \<longrightarrow> v_goodFor v_perfection v_bearer"
  and "v_suitable v_perfection v_bearer \<longrightarrow> v_desirableFor v_perfection v_bearer"
  using assms by blast+

lemma suitability_and_appetibility_with_reduced_premises:
  assumes h_fitting: "v_suitable v_perfection v_bearer"
    and h_goodness: "v_suitable v_perfection v_bearer \<longrightarrow> v_goodFor v_perfection v_bearer"
    and h_suitabilityMakesDesirable: "v_suitable v_perfection v_bearer \<longrightarrow> v_desirableFor
      v_perfection v_bearer"
    and h_withoutDesire: "\<not> v_isDesiredBy v_perfection v_bearer"
  shows "v_goodFor v_perfection v_bearer \<and> v_desirableFor v_perfection v_bearer \<and> \<not> v_isDesiredBy
      v_perfection v_bearer"
  using assms by blast

end

text \<open>DM 11.1. The original declaration is @{thm [source] Foundations11.evil_as_privation}.\<close>
context
  fixes v_subject :: "'s0"
    and v_dueToSubject :: "'s0 \<Rightarrow> 's1 \<Rightarrow> bool"
    and v_present :: "'s0 \<Rightarrow> 's1 \<Rightarrow> bool"
    and v_hasIntrinsicDefect :: "'s0 \<Rightarrow> bool"
begin

private lemma evil_as_privation_canonical_check:
  assumes h_privation: "\<forall>v0::'s0. v_hasIntrinsicDefect v0 \<longleftrightarrow> (\<exists>v1::'s1.
      v_dueToSubject v0 v1 \<and> \<not> v_present v0 v1)"
    and h_integrity: "\<forall>v0::'s1. v_dueToSubject v_subject v0 \<longrightarrow> v_present v_subject v0"
  shows "\<not> v_hasIntrinsicDefect v_subject"
  by (insert assms; rule Foundations11.evil_as_privation; assumption)

lemma evil_as_privation_premise_reduction:
  assumes h_privation: "\<forall>v0::'s0. v_hasIntrinsicDefect v0 \<longleftrightarrow> (\<exists>v1::'s1.
      v_dueToSubject v0 v1 \<and> \<not> v_present v0 v1)"
  shows "v_hasIntrinsicDefect v_subject \<longrightarrow> (\<exists>v0::'s1. v_dueToSubject v_subject v0 \<and>
      \<not> v_present v_subject v0)"
  using assms by blast+

lemma evil_as_privation_with_reduced_premises:
  assumes h_privation: "v_hasIntrinsicDefect v_subject \<longrightarrow> (\<exists>v0::'s1. v_dueToSubject
      v_subject v0 \<and> \<not> v_present v_subject v0)"
    and h_integrity: "\<forall>v0::'s1. v_dueToSubject v_subject v0 \<longrightarrow> v_present v_subject v0"
  shows "\<not> v_hasIntrinsicDefect v_subject"
  using assms by blast

end

text \<open>DM 12.1. The original declaration is @{thm [source] CausesXII.dm_12_01_priority_and_causation}.\<close>
context
  fixes v_causes :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_principle :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_contributesToExistence :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_p :: "'s0"
    and v_change :: "'s0"
begin

private lemma dm_12_01_priority_and_causation_canonical_check:
  assumes h_cause_principle: "\<forall>v0::'s0. \<forall>v1::'s0. v_causes v0 v1 \<longrightarrow> v_principle
      v0 v1"
    and h_communication: "\<forall>v0::'s0. \<forall>v1::'s0. v_causes v0 v1 \<longrightarrow>
      v_contributesToExistence v0 v1"
    and h_starting_point: "v_principle v_p v_change"
    and h_privation: "\<not> v_contributesToExistence v_p v_change"
  shows "(\<forall>v0::'s0. \<forall>v1::'s0. v_causes v0 v1 \<longrightarrow> v_principle v0 v1) \<and>
      (\<exists>v0::'s0. v_principle v0 v_change \<and> \<not> v_causes v0 v_change)"
  by (insert assms; rule CausesXII.dm_12_01_priority_and_causation; assumption)

lemma dm_12_01_priority_and_causation_premise_reduction:
  assumes h_communication: "\<forall>v0::'s0. \<forall>v1::'s0. v_causes v0 v1 \<longrightarrow>
      v_contributesToExistence v0 v1"
  shows "v_causes v_p v_change \<longrightarrow> v_contributesToExistence v_p v_change"
  using assms by blast+

lemma dm_12_01_priority_and_causation_with_reduced_premises:
  assumes h_cause_principle: "\<forall>v0::'s0. \<forall>v1::'s0. v_causes v0 v1 \<longrightarrow> v_principle
      v0 v1"
    and h_communication: "v_causes v_p v_change \<longrightarrow> v_contributesToExistence v_p v_change"
    and h_starting_point: "v_principle v_p v_change"
    and h_privation: "\<not> v_contributesToExistence v_p v_change"
  shows "(\<forall>v0::'s0. \<forall>v1::'s0. v_causes v0 v1 \<longrightarrow> v_principle v0 v1) \<and>
      (\<exists>v0::'s0. v_principle v0 v_change \<and> \<not> v_causes v0 v_change)"
  using assms by blast

end

text \<open>DM 12.2. The original declaration is @{thm [source] CausesXII.dm_12_02_dependence_in_being}.\<close>
context
  fixes v_causes :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_principle :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_contributesToExistence :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_dependsForExistenceOn :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_distinctBeing :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_x :: "'s0"
    and v_y :: "'s0"
begin

private lemma dm_12_02_dependence_in_being_canonical_check:
  assumes h_definition: "v_causes v_x v_y \<longleftrightarrow> v_principle v_x v_y \<and>
      v_contributesToExistence v_x v_y"
    and h_participation: "v_contributesToExistence v_x v_y \<longrightarrow> v_dependsForExistenceOn v_y v_x
      \<and> v_distinctBeing v_y v_x"
    and h_correlation_only: "\<not> v_dependsForExistenceOn v_y v_x"
  shows "\<not> v_causes v_x v_y"
  by (insert assms; rule CausesXII.dm_12_02_dependence_in_being; assumption)

lemma dm_12_02_dependence_in_being_premise_reduction:
  assumes h_definition: "v_causes v_x v_y \<longleftrightarrow> v_principle v_x v_y \<and>
      v_contributesToExistence v_x v_y"
    and h_participation: "v_contributesToExistence v_x v_y \<longrightarrow> v_dependsForExistenceOn v_y v_x
      \<and> v_distinctBeing v_y v_x"
  shows "v_causes v_x v_y \<longrightarrow> v_contributesToExistence v_x v_y"
  and "v_contributesToExistence v_x v_y \<longrightarrow> v_dependsForExistenceOn v_y v_x"
  using assms by blast+

lemma dm_12_02_dependence_in_being_with_reduced_premises:
  assumes h_definition: "v_causes v_x v_y \<longrightarrow> v_contributesToExistence v_x v_y"
    and h_participation: "v_contributesToExistence v_x v_y \<longrightarrow> v_dependsForExistenceOn v_y v_x"
    and h_correlation_only: "\<not> v_dependsForExistenceOn v_y v_x"
  shows "\<not> v_causes v_x v_y"
  using assms by blast

lemma dm_12_02_dependence_in_being_recovers_participation:
  assumes h_participation: "v_contributesToExistence v_x v_y \<longrightarrow> v_dependsForExistenceOn v_y v_x"
    and h_correlation_only: "\<not> v_dependsForExistenceOn v_y v_x"
  shows "v_contributesToExistence v_x v_y \<longrightarrow> v_dependsForExistenceOn v_y v_x \<and>
      v_distinctBeing v_y v_x"
  using assms by blast

lemma dm_12_02_dependence_in_being_recovers_definition:
  assumes h_definition: "v_causes v_x v_y \<longrightarrow> v_contributesToExistence v_x v_y"
    and h_participation: "v_contributesToExistence v_x v_y \<longrightarrow> v_dependsForExistenceOn v_y v_x"
    and h_correlation_only: "\<not> v_dependsForExistenceOn v_y v_x"
  shows "v_causes v_x v_y \<longleftrightarrow> v_principle v_x v_y \<and> v_contributesToExistence v_x v_y"
  using assms by blast

end

text \<open>DM 13.5. The original declaration is @{thm [source] CausesXIII.dm_13_05_pure_receptive_potency}.\<close>
context
  fixes v_realSubject :: "'s0 \<Rightarrow> bool"
    and v_onlyReceivesForm :: "'s0 \<Rightarrow> bool"
    and v_actuallyExists :: "'s0 \<Rightarrow> bool"
    and v_contributesOnlyCapacityToReceiveForm :: "'s0 \<Rightarrow> bool"
    and v_intrinsicallyIncludesAct :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_m :: "'s0"
begin

private lemma dm_13_05_pure_receptive_potency_canonical_check:
  assumes h_matter: "v_realSubject v_m \<and> v_onlyReceivesForm v_m"
    and h_reality: "v_realSubject v_m \<longrightarrow> v_actuallyExists v_m"
    and h_receptivity: "v_onlyReceivesForm v_m \<longrightarrow> \<not> (\<exists>v0::'s0.
      v_intrinsicallyIncludesAct v_m v0)"
    and h_purity: "v_contributesOnlyCapacityToReceiveForm v_m \<longleftrightarrow> v_onlyReceivesForm v_m
      \<and> \<not> (\<exists>v0::'s0. v_intrinsicallyIncludesAct v_m v0)"
  shows "v_actuallyExists v_m \<and> v_contributesOnlyCapacityToReceiveForm v_m"
  by (insert assms; rule CausesXIII.dm_13_05_pure_receptive_potency; assumption)

lemma dm_13_05_pure_receptive_potency_premise_reduction:
  assumes h_purity: "v_contributesOnlyCapacityToReceiveForm v_m \<longleftrightarrow> v_onlyReceivesForm v_m
      \<and> \<not> (\<exists>v0::'s0. v_intrinsicallyIncludesAct v_m v0)"
  shows "v_onlyReceivesForm v_m \<and> \<not> (\<exists>v0::'s0. v_intrinsicallyIncludesAct v_m v0)
      \<longrightarrow> v_contributesOnlyCapacityToReceiveForm v_m"
  using assms by blast+

lemma dm_13_05_pure_receptive_potency_with_reduced_premises:
  assumes h_matter: "v_realSubject v_m \<and> v_onlyReceivesForm v_m"
    and h_reality: "v_realSubject v_m \<longrightarrow> v_actuallyExists v_m"
    and h_receptivity: "v_onlyReceivesForm v_m \<longrightarrow> \<not> (\<exists>v0::'s0.
      v_intrinsicallyIncludesAct v_m v0)"
    and h_purity: "v_onlyReceivesForm v_m \<and> \<not> (\<exists>v0::'s0. v_intrinsicallyIncludesAct v_m v0)
      \<longrightarrow> v_contributesOnlyCapacityToReceiveForm v_m"
  shows "v_actuallyExists v_m \<and> v_contributesOnlyCapacityToReceiveForm v_m"
  using assms by blast

lemma dm_13_05_pure_receptive_potency_recovers_purity:
  assumes h_matter: "v_realSubject v_m \<and> v_onlyReceivesForm v_m"
    and h_receptivity: "v_onlyReceivesForm v_m \<longrightarrow> \<not> (\<exists>v0::'s0.
      v_intrinsicallyIncludesAct v_m v0)"
    and h_purity: "v_onlyReceivesForm v_m \<and> \<not> (\<exists>v0::'s0. v_intrinsicallyIncludesAct v_m v0)
      \<longrightarrow> v_contributesOnlyCapacityToReceiveForm v_m"
  shows "v_contributesOnlyCapacityToReceiveForm v_m \<longleftrightarrow> v_onlyReceivesForm v_m \<and> \<not>
      (\<exists>v0::'s0. v_intrinsicallyIncludesAct v_m v0)"
  using assms by blast

end

text \<open>DM 13.7. The original declaration is @{thm [source] CausesXIII.dm_13_07_effects_of_matter}.\<close>
context
  fixes v_inheresIn :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_producedFromSubject :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_isMaterialConstituentOf :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_materiallyCauses :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_m :: "'s0"
    and v_g :: "'s0"
    and v_f :: "'s0"
    and v_whole :: "'s0"
begin

private lemma dm_13_07_effects_of_matter_canonical_check:
  assumes h_generation: "v_inheresIn v_g v_m"
    and h_form: "v_producedFromSubject v_f v_m"
    and h_composition: "v_isMaterialConstituentOf v_m v_whole"
    and h_support: "\<forall>v0::'s0. v_inheresIn v0 v_m \<or> v_producedFromSubject v0 v_m \<or>
      v_isMaterialConstituentOf v_m v0 \<longrightarrow> v_materiallyCauses v_m v0"
  shows "v_materiallyCauses v_m v_g \<and> v_materiallyCauses v_m v_f \<and> v_materiallyCauses v_m v_whole"
  by (insert assms; rule CausesXIII.dm_13_07_effects_of_matter; assumption)

lemma dm_13_07_effects_of_matter_premise_reduction:
  assumes h_support: "\<forall>v0::'s0. v_inheresIn v0 v_m \<or> v_producedFromSubject v0 v_m \<or>
      v_isMaterialConstituentOf v_m v0 \<longrightarrow> v_materiallyCauses v_m v0"
  shows "(v_inheresIn v_g v_m \<or> v_producedFromSubject v_g v_m \<or> v_isMaterialConstituentOf v_m v_g
      \<longrightarrow> v_materiallyCauses v_m v_g) \<and> (v_inheresIn v_f v_m \<or> v_producedFromSubject v_f
      v_m \<or> v_isMaterialConstituentOf v_m v_f \<longrightarrow> v_materiallyCauses v_m v_f) \<and>
      (v_inheresIn v_whole v_m \<or> v_producedFromSubject v_whole v_m \<or> v_isMaterialConstituentOf v_m
      v_whole \<longrightarrow> v_materiallyCauses v_m v_whole)"
  using assms by blast+

lemma dm_13_07_effects_of_matter_with_reduced_premises:
  assumes h_generation: "v_inheresIn v_g v_m"
    and h_form: "v_producedFromSubject v_f v_m"
    and h_composition: "v_isMaterialConstituentOf v_m v_whole"
    and h_support: "(v_inheresIn v_g v_m \<or> v_producedFromSubject v_g v_m \<or> v_isMaterialConstituentOf v_m
      v_g \<longrightarrow> v_materiallyCauses v_m v_g) \<and> (v_inheresIn v_f v_m \<or> v_producedFromSubject
      v_f v_m \<or> v_isMaterialConstituentOf v_m v_f \<longrightarrow> v_materiallyCauses v_m v_f) \<and>
      (v_inheresIn v_whole v_m \<or> v_producedFromSubject v_whole v_m \<or> v_isMaterialConstituentOf v_m
      v_whole \<longrightarrow> v_materiallyCauses v_m v_whole)"
  shows "v_materiallyCauses v_m v_g \<and> v_materiallyCauses v_m v_f \<and> v_materiallyCauses v_m v_whole"
  using assms by blast

end

text \<open>DM 15.2. The original declaration is @{thm [source] CausesXV.dm_15_02_eduction_and_creation}.\<close>
context
  fixes v_producedIn :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_dependsInBecoming :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_producedFromMatter :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_created :: "'s0 \<Rightarrow> bool"
    and v_f :: "'s0"
    and v_m :: "'s0"
    and v_soul :: "'s0"
begin

private lemma dm_15_02_eduction_and_creation_canonical_check:
  assumes h_material_origin: "v_producedIn v_f v_m \<and> v_dependsInBecoming v_f v_m"
    and h_eduction: "\<forall>v0::'s0. v_producedFromMatter v0 v_m \<longleftrightarrow> v_producedIn v0 v_m
      \<and> v_dependsInBecoming v0 v_m"
    and h_soul_rule: "\<not> v_dependsInBecoming v_soul v_m"
    and h_production: "v_created v_soul \<or> v_producedFromMatter v_soul v_m"
  shows "v_producedFromMatter v_f v_m \<and> v_created v_soul \<and> \<not> v_producedFromMatter v_soul v_m"
  by (insert assms; rule CausesXV.dm_15_02_eduction_and_creation; assumption)

lemma dm_15_02_eduction_and_creation_premise_reduction:
  assumes h_eduction: "\<forall>v0::'s0. v_producedFromMatter v0 v_m \<longleftrightarrow> v_producedIn v0 v_m
      \<and> v_dependsInBecoming v0 v_m"
  shows "(v_producedIn v_f v_m \<and> v_dependsInBecoming v_f v_m \<longrightarrow> v_producedFromMatter v_f
      v_m) \<and> (v_producedFromMatter v_soul v_m \<longrightarrow> v_dependsInBecoming v_soul v_m)"
  using assms by blast+

lemma dm_15_02_eduction_and_creation_with_reduced_premises:
  assumes h_material_origin: "v_producedIn v_f v_m \<and> v_dependsInBecoming v_f v_m"
    and h_eduction: "(v_producedIn v_f v_m \<and> v_dependsInBecoming v_f v_m \<longrightarrow>
      v_producedFromMatter v_f v_m) \<and> (v_producedFromMatter v_soul v_m \<longrightarrow>
      v_dependsInBecoming v_soul v_m)"
    and h_soul_rule: "\<not> v_dependsInBecoming v_soul v_m"
    and h_production: "v_created v_soul \<or> v_producedFromMatter v_soul v_m"
  shows "v_producedFromMatter v_f v_m \<and> v_created v_soul \<and> \<not> v_producedFromMatter v_soul v_m"
  using assms by blast

end

text \<open>DM 15.6. The original declaration is @{thm [source] CausesXV.dm_15_06_union_as_formal_causality}.\<close>
context
  fixes v_formallyCauses :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_actuallyGivesFormTo :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_unitedTo :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_formExists :: "'s0 \<Rightarrow> bool"
    and v_f :: "'s0"
    and v_m :: "'s0"
begin

private lemma dm_15_06_union_as_formal_causality_canonical_check:
  assumes h_exercise: "v_formallyCauses v_f v_m \<longleftrightarrow> v_actuallyGivesFormTo v_f v_m"
    and h_union: "v_actuallyGivesFormTo v_f v_m \<longleftrightarrow> v_unitedTo v_f v_m"
    and h_separated: "v_formExists v_f \<and> \<not> v_unitedTo v_f v_m"
  shows "(v_formallyCauses v_f v_m \<longleftrightarrow> v_unitedTo v_f v_m) \<and> v_formExists v_f \<and>
      \<not> v_formallyCauses v_f v_m"
  by (insert assms; rule CausesXV.dm_15_06_union_as_formal_causality; assumption)

lemma dm_15_06_union_as_formal_causality_premise_reduction:
  assumes h_exercise: "v_formallyCauses v_f v_m \<longleftrightarrow> v_actuallyGivesFormTo v_f v_m"
    and h_union: "v_actuallyGivesFormTo v_f v_m \<longleftrightarrow> v_unitedTo v_f v_m"
  shows "v_formallyCauses v_f v_m \<longrightarrow> v_actuallyGivesFormTo v_f v_m"
  and "v_actuallyGivesFormTo v_f v_m \<longrightarrow> v_unitedTo v_f v_m"
  using assms by blast+

lemma dm_15_06_union_as_formal_causality_with_reduced_premises:
  assumes h_exercise: "v_formallyCauses v_f v_m \<longrightarrow> v_actuallyGivesFormTo v_f v_m"
    and h_union: "v_actuallyGivesFormTo v_f v_m \<longrightarrow> v_unitedTo v_f v_m"
    and h_separated: "v_formExists v_f \<and> \<not> v_unitedTo v_f v_m"
  shows "(v_formallyCauses v_f v_m \<longleftrightarrow> v_unitedTo v_f v_m) \<and> v_formExists v_f \<and>
      \<not> v_formallyCauses v_f v_m"
  using assms by blast

lemma dm_15_06_union_as_formal_causality_recovers_union:
  assumes h_union: "v_actuallyGivesFormTo v_f v_m \<longrightarrow> v_unitedTo v_f v_m"
    and h_separated: "v_formExists v_f \<and> \<not> v_unitedTo v_f v_m"
  shows "v_actuallyGivesFormTo v_f v_m \<longleftrightarrow> v_unitedTo v_f v_m"
  using assms by blast

lemma dm_15_06_union_as_formal_causality_recovers_exercise:
  assumes h_exercise: "v_formallyCauses v_f v_m \<longrightarrow> v_actuallyGivesFormTo v_f v_m"
    and h_union: "v_actuallyGivesFormTo v_f v_m \<longrightarrow> v_unitedTo v_f v_m"
    and h_separated: "v_formExists v_f \<and> \<not> v_unitedTo v_f v_m"
  shows "v_formallyCauses v_f v_m \<longleftrightarrow> v_actuallyGivesFormTo v_f v_m"
  using assms by blast

end

text \<open>DM 15.11. The original declaration is @{thm [source] CausesXV.dm_15_11_metaphysical_form}.\<close>
context
  fixes v_physicallyInforms :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_givesFormToDistinctSubject :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_completeEssenceOf :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_specificDifferenceOf :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_nature :: "'s0"
    and v_difference :: "'s0"
    and v_thing :: "'s0"
begin

private lemma dm_15_11_metaphysical_form_canonical_check:
  assumes h_physical: "\<forall>v0::'s0. v_physicallyInforms v0 v_thing \<longrightarrow>
      v_givesFormToDistinctSubject v0 v_thing"
    and h_whole: "v_completeEssenceOf v_nature v_thing \<and> \<not> v_givesFormToDistinctSubject v_nature
      v_thing"
    and h_logical: "v_specificDifferenceOf v_difference v_thing \<and> \<not> v_givesFormToDistinctSubject
      v_difference v_thing"
  shows "\<not> v_physicallyInforms v_nature v_thing \<and> \<not> v_physicallyInforms v_difference v_thing"
  by (insert assms; rule CausesXV.dm_15_11_metaphysical_form; assumption)

lemma dm_15_11_metaphysical_form_premise_reduction:
  assumes h_physical: "\<forall>v0::'s0. v_physicallyInforms v0 v_thing \<longrightarrow>
      v_givesFormToDistinctSubject v0 v_thing"
    and h_whole: "v_completeEssenceOf v_nature v_thing \<and> \<not> v_givesFormToDistinctSubject v_nature
      v_thing"
    and h_logical: "v_specificDifferenceOf v_difference v_thing \<and> \<not> v_givesFormToDistinctSubject
      v_difference v_thing"
  shows "(v_physicallyInforms v_nature v_thing \<longrightarrow> v_givesFormToDistinctSubject v_nature v_thing)
      \<and> (v_physicallyInforms v_difference v_thing \<longrightarrow> v_givesFormToDistinctSubject
      v_difference v_thing)"
  and "\<not> v_givesFormToDistinctSubject v_nature v_thing"
  and "\<not> v_givesFormToDistinctSubject v_difference v_thing"
  using assms by blast+

lemma dm_15_11_metaphysical_form_with_reduced_premises:
  assumes h_physical: "(v_physicallyInforms v_nature v_thing \<longrightarrow> v_givesFormToDistinctSubject
      v_nature v_thing) \<and> (v_physicallyInforms v_difference v_thing \<longrightarrow>
      v_givesFormToDistinctSubject v_difference v_thing)"
    and h_whole: "\<not> v_givesFormToDistinctSubject v_nature v_thing"
    and h_logical: "\<not> v_givesFormToDistinctSubject v_difference v_thing"
  shows "\<not> v_physicallyInforms v_nature v_thing \<and> \<not> v_physicallyInforms v_difference v_thing"
  using assms by blast

end

text \<open>DM 16.1. The original declaration is @{thm [source] CausesXVI.dm_16_01_accidental_information}.\<close>
context
  fixes v_propertyUnitedToBearer :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_directlyModifiesBearer :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_makesAnInternalDifferenceTo :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_f :: "'s0"
    and v_mode :: "'s0"
    and v_label :: "'s0"
    and v_s :: "'s0"
begin

private lemma dm_16_01_accidental_information_canonical_check:
  assumes h_full: "v_propertyUnitedToBearer v_f v_s"
    and h_modal: "v_directlyModifiesBearer v_mode v_s"
    and h_external: "\<not> v_propertyUnitedToBearer v_label v_s \<and> \<not> v_directlyModifiesBearer v_label
      v_s"
    and h_formal: "\<forall>v0::'s0. v_makesAnInternalDifferenceTo v0 v_s \<longleftrightarrow>
      v_propertyUnitedToBearer v0 v_s \<or> v_directlyModifiesBearer v0 v_s"
  shows "v_makesAnInternalDifferenceTo v_f v_s \<and> v_makesAnInternalDifferenceTo v_mode v_s \<and> \<not>
      v_makesAnInternalDifferenceTo v_label v_s"
  by (insert assms; rule CausesXVI.dm_16_01_accidental_information; assumption)

lemma dm_16_01_accidental_information_premise_reduction:
  assumes h_formal: "\<forall>v0::'s0. v_makesAnInternalDifferenceTo v0 v_s \<longleftrightarrow>
      v_propertyUnitedToBearer v0 v_s \<or> v_directlyModifiesBearer v0 v_s"
  shows "(v_propertyUnitedToBearer v_f v_s \<or> v_directlyModifiesBearer v_f v_s \<longrightarrow>
      v_makesAnInternalDifferenceTo v_f v_s) \<and> (v_propertyUnitedToBearer v_mode v_s \<or>
      v_directlyModifiesBearer v_mode v_s \<longrightarrow> v_makesAnInternalDifferenceTo v_mode v_s) \<and>
      (v_makesAnInternalDifferenceTo v_label v_s \<longrightarrow> v_propertyUnitedToBearer v_label v_s \<or>
      v_directlyModifiesBearer v_label v_s)"
  using assms by blast+

lemma dm_16_01_accidental_information_with_reduced_premises:
  assumes h_full: "v_propertyUnitedToBearer v_f v_s"
    and h_modal: "v_directlyModifiesBearer v_mode v_s"
    and h_external: "\<not> v_propertyUnitedToBearer v_label v_s \<and> \<not> v_directlyModifiesBearer v_label
      v_s"
    and h_formal: "(v_propertyUnitedToBearer v_f v_s \<or> v_directlyModifiesBearer v_f v_s \<longrightarrow>
      v_makesAnInternalDifferenceTo v_f v_s) \<and> (v_propertyUnitedToBearer v_mode v_s \<or>
      v_directlyModifiesBearer v_mode v_s \<longrightarrow> v_makesAnInternalDifferenceTo v_mode v_s) \<and>
      (v_makesAnInternalDifferenceTo v_label v_s \<longrightarrow> v_propertyUnitedToBearer v_label v_s \<or>
      v_directlyModifiesBearer v_label v_s)"
  shows "v_makesAnInternalDifferenceTo v_f v_s \<and> v_makesAnInternalDifferenceTo v_mode v_s \<and> \<not>
      v_makesAnInternalDifferenceTo v_label v_s"
  using assms by blast

end

text \<open>DM 17.1. The original declaration is @{thm [source] CausesXVII.dm_17_01_efficient_origin}.\<close>
context
  fixes v_activeSourceOfEffect :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_actionPerformedBy :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_produces :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_efficientCause :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_agent :: "'s0"
    and v_subject :: "'s0"
    and v_effect :: "'s0"
begin

private lemma dm_17_01_efficient_origin_canonical_check:
  assumes h_origin: "v_activeSourceOfEffect v_agent v_effect"
    and h_action: "\<forall>v0::'s0. v_activeSourceOfEffect v0 v_effect \<longleftrightarrow> (\<exists>v1::'s0.
      v_actionPerformedBy v1 v0 \<and> v_produces v1 v_effect)"
    and h_efficiency: "\<forall>v0::'s0. v_efficientCause v0 v_effect \<longleftrightarrow> (\<exists>v1::'s0.
      v_actionPerformedBy v1 v0 \<and> v_produces v1 v_effect)"
    and h_receptivity: "\<not> v_activeSourceOfEffect v_subject v_effect"
  shows "v_efficientCause v_agent v_effect \<and> \<not> v_efficientCause v_subject v_effect"
  by (insert assms; rule CausesXVII.dm_17_01_efficient_origin; assumption)

lemma dm_17_01_efficient_origin_premise_reduction:
  assumes h_action: "\<forall>v0::'s0. v_activeSourceOfEffect v0 v_effect \<longleftrightarrow>
      (\<exists>v1::'s0. v_actionPerformedBy v1 v0 \<and> v_produces v1 v_effect)"
    and h_efficiency: "\<forall>v0::'s0. v_efficientCause v0 v_effect \<longleftrightarrow> (\<exists>v1::'s0.
      v_actionPerformedBy v1 v0 \<and> v_produces v1 v_effect)"
  shows "(v_activeSourceOfEffect v_agent v_effect \<longrightarrow> (\<exists>v0::'s0. v_actionPerformedBy v0
      v_agent \<and> v_produces v0 v_effect)) \<and> ((\<exists>v0::'s0. v_actionPerformedBy v0 v_subject \<and>
      v_produces v0 v_effect) \<longrightarrow> v_activeSourceOfEffect v_subject v_effect)"
  and "((\<exists>v0::'s0. v_actionPerformedBy v0 v_agent \<and> v_produces v0 v_effect) \<longrightarrow>
      v_efficientCause v_agent v_effect) \<and> (v_efficientCause v_subject v_effect \<longrightarrow>
      (\<exists>v0::'s0. v_actionPerformedBy v0 v_subject \<and> v_produces v0 v_effect))"
  using assms by blast+

lemma dm_17_01_efficient_origin_with_reduced_premises:
  assumes h_origin: "v_activeSourceOfEffect v_agent v_effect"
    and h_action: "(v_activeSourceOfEffect v_agent v_effect \<longrightarrow> (\<exists>v0::'s0.
      v_actionPerformedBy v0 v_agent \<and> v_produces v0 v_effect)) \<and> ((\<exists>v0::'s0.
      v_actionPerformedBy v0 v_subject \<and> v_produces v0 v_effect) \<longrightarrow> v_activeSourceOfEffect
      v_subject v_effect)"
    and h_efficiency: "((\<exists>v0::'s0. v_actionPerformedBy v0 v_agent \<and> v_produces v0 v_effect)
      \<longrightarrow> v_efficientCause v_agent v_effect) \<and> (v_efficientCause v_subject v_effect
      \<longrightarrow> (\<exists>v0::'s0. v_actionPerformedBy v0 v_subject \<and> v_produces v0 v_effect))"
    and h_receptivity: "\<not> v_activeSourceOfEffect v_subject v_effect"
  shows "v_efficientCause v_agent v_effect \<and> \<not> v_efficientCause v_subject v_effect"
  using assms by blast

end

text \<open>DM 17.2. The original declaration is @{thm [source] CausesXVII.dm_17_02_principal_and_instrumental}.\<close>
context
  fixes v_principalAgent :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_reallyProduces :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_proportionatePower :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_strictInstrument :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_subordinateToFirst :: "'s0 \<Rightarrow> bool"
    and v_a :: "'s0"
    and v_e :: "'s0"
begin

private lemma dm_17_02_principal_and_instrumental_canonical_check:
  assumes h_principal: "v_principalAgent v_a v_e \<longleftrightarrow> v_reallyProduces v_a v_e \<and>
      v_proportionatePower v_a v_e"
    and h_instrument: "v_strictInstrument v_a v_e \<longrightarrow> \<not> v_proportionatePower v_a v_e"
    and h_secondary: "v_subordinateToFirst v_a \<and> v_reallyProduces v_a v_e \<and> v_proportionatePower v_a
      v_e"
  shows "v_subordinateToFirst v_a \<and> v_principalAgent v_a v_e \<and> \<not> v_strictInstrument v_a v_e"
  by (insert assms; rule CausesXVII.dm_17_02_principal_and_instrumental; assumption)

lemma dm_17_02_principal_and_instrumental_premise_reduction:
  assumes h_principal: "v_principalAgent v_a v_e \<longleftrightarrow> v_reallyProduces v_a v_e \<and>
      v_proportionatePower v_a v_e"
  shows "v_reallyProduces v_a v_e \<and> v_proportionatePower v_a v_e \<longrightarrow> v_principalAgent v_a
      v_e"
  using assms by blast+

lemma dm_17_02_principal_and_instrumental_with_reduced_premises:
  assumes h_principal: "v_reallyProduces v_a v_e \<and> v_proportionatePower v_a v_e \<longrightarrow>
      v_principalAgent v_a v_e"
    and h_instrument: "v_strictInstrument v_a v_e \<longrightarrow> \<not> v_proportionatePower v_a v_e"
    and h_secondary: "v_subordinateToFirst v_a \<and> v_reallyProduces v_a v_e \<and> v_proportionatePower v_a
      v_e"
  shows "v_subordinateToFirst v_a \<and> v_principalAgent v_a v_e \<and> \<not> v_strictInstrument v_a v_e"
  using assms by blast

lemma dm_17_02_principal_and_instrumental_recovers_principal:
  assumes h_principal: "v_reallyProduces v_a v_e \<and> v_proportionatePower v_a v_e \<longrightarrow>
      v_principalAgent v_a v_e"
    and h_secondary: "v_subordinateToFirst v_a \<and> v_reallyProduces v_a v_e \<and> v_proportionatePower v_a
      v_e"
  shows "v_principalAgent v_a v_e \<longleftrightarrow> v_reallyProduces v_a v_e \<and> v_proportionatePower v_a
      v_e"
  using assms by blast

end

text \<open>DM 18.10. The original declaration is @{thm [source] CausesXVIII.dm_18_10_action_is_causality}.\<close>
context
  fixes v_directlyConnectsProducerAndEffect :: "'s0 \<Rightarrow> 's0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_a :: "'s0"
    and v_e :: "'s0"
    and v_act :: "'s0"
    and v_c :: "'s0"
begin

private lemma dm_18_10_action_is_causality_canonical_check:
  assumes h_action: "v_directlyConnectsProducerAndEffect v_act v_a v_e"
    and h_causality: "v_directlyConnectsProducerAndEffect v_c v_a v_e"
    and h_unity: "\<forall>v0::'s0. \<forall>v1::'s0. v_directlyConnectsProducerAndEffect v0 v_a v_e \<and>
      v_directlyConnectsProducerAndEffect v1 v_a v_e \<longrightarrow> v0 = v1"
  shows "v_c = v_act"
  by (insert assms; rule CausesXVIII.dm_18_10_action_is_causality; assumption)

lemma dm_18_10_action_is_causality_premise_reduction:
  assumes h_unity: "\<forall>v0::'s0. \<forall>v1::'s0. v_directlyConnectsProducerAndEffect v0 v_a v_e \<and>
      v_directlyConnectsProducerAndEffect v1 v_a v_e \<longrightarrow> v0 = v1"
  shows "v_directlyConnectsProducerAndEffect v_c v_a v_e \<and> v_directlyConnectsProducerAndEffect v_act v_a
      v_e \<longrightarrow> v_c = v_act"
  using assms by blast+

lemma dm_18_10_action_is_causality_with_reduced_premises:
  assumes h_action: "v_directlyConnectsProducerAndEffect v_act v_a v_e"
    and h_causality: "v_directlyConnectsProducerAndEffect v_c v_a v_e"
    and h_unity: "v_directlyConnectsProducerAndEffect v_c v_a v_e \<and> v_directlyConnectsProducerAndEffect
      v_act v_a v_e \<longrightarrow> v_c = v_act"
  shows "v_c = v_act"
  using assms by metis

end

text \<open>DM 19.5. The original declaration is @{thm [source] CausesXIX.dm_19_05_will_and_intellect}.\<close>
context
  fixes v_presentsAlternatives :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_makesTheChoice :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_rootOfFreedom :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_facultyThatMakesTheChoice :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_reason :: "'s0"
    and v_will :: "'s0"
    and v_a :: "'s0"
begin

private lemma dm_19_05_will_and_intellect_canonical_check:
  assumes h_presentation: "v_presentsAlternatives v_reason v_a \<and> \<not> v_makesTheChoice v_reason v_a"
    and h_choice: "v_makesTheChoice v_will v_a"
    and h_root: "v_presentsAlternatives v_reason v_a \<longrightarrow> v_rootOfFreedom v_reason v_a"
    and h_seat: "\<forall>v0::'s0. v_facultyThatMakesTheChoice v0 v_a \<longleftrightarrow> v_makesTheChoice v0
      v_a"
  shows "v_rootOfFreedom v_reason v_a \<and> v_facultyThatMakesTheChoice v_will v_a \<and> \<not>
      v_facultyThatMakesTheChoice v_reason v_a"
  by (insert assms; rule CausesXIX.dm_19_05_will_and_intellect; assumption)

lemma dm_19_05_will_and_intellect_premise_reduction:
  assumes h_seat: "\<forall>v0::'s0. v_facultyThatMakesTheChoice v0 v_a \<longleftrightarrow> v_makesTheChoice
      v0 v_a"
  shows "(v_makesTheChoice v_will v_a \<longrightarrow> v_facultyThatMakesTheChoice v_will v_a) \<and>
      (v_facultyThatMakesTheChoice v_reason v_a \<longrightarrow> v_makesTheChoice v_reason v_a)"
  using assms by blast+

lemma dm_19_05_will_and_intellect_with_reduced_premises:
  assumes h_presentation: "v_presentsAlternatives v_reason v_a \<and> \<not> v_makesTheChoice v_reason v_a"
    and h_choice: "v_makesTheChoice v_will v_a"
    and h_root: "v_presentsAlternatives v_reason v_a \<longrightarrow> v_rootOfFreedom v_reason v_a"
    and h_seat: "(v_makesTheChoice v_will v_a \<longrightarrow> v_facultyThatMakesTheChoice v_will v_a) \<and>
      (v_facultyThatMakesTheChoice v_reason v_a \<longrightarrow> v_makesTheChoice v_reason v_a)"
  shows "v_rootOfFreedom v_reason v_a \<and> v_facultyThatMakesTheChoice v_will v_a \<and> \<not>
      v_facultyThatMakesTheChoice v_reason v_a"
  using assms by blast

end

text \<open>DM 19.10. The original declaration is @{thm [source] CausesXIX.dm_19_10_relative_and_absolute_contingency}.\<close>
context
  fixes v_canFreelyWithholdApplication :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_mustApplyCauseForEffect :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_canFailInWholeOrder :: "'s0 \<Rightarrow> bool"
    and v_canOccurInWholeOrder :: "'s0 \<Rightarrow> bool"
    and v_contingentInWholeOrder :: "'s0 \<Rightarrow> bool"
    and v_e :: "'s0"
    and v_a :: "'s0"
begin

private lemma dm_19_10_relative_and_absolute_contingency_canonical_check:
  assumes h_application: "v_canFreelyWithholdApplication v_a v_e"
    and h_dependence: "v_mustApplyCauseForEffect v_a v_e"
    and h_alternatives: "v_canFreelyWithholdApplication v_a v_e \<and> v_mustApplyCauseForEffect v_a v_e
      \<longrightarrow> v_canFailInWholeOrder v_e"
    and h_possibility: "v_canOccurInWholeOrder v_e"
    and h_contingency: "v_contingentInWholeOrder v_e \<longleftrightarrow> v_canOccurInWholeOrder v_e \<and>
      v_canFailInWholeOrder v_e"
  shows "v_contingentInWholeOrder v_e"
  by (insert assms; rule CausesXIX.dm_19_10_relative_and_absolute_contingency; assumption)

lemma dm_19_10_relative_and_absolute_contingency_premise_reduction:
  assumes h_contingency: "v_contingentInWholeOrder v_e \<longleftrightarrow> v_canOccurInWholeOrder v_e \<and>
      v_canFailInWholeOrder v_e"
  shows "v_canOccurInWholeOrder v_e \<and> v_canFailInWholeOrder v_e \<longrightarrow> v_contingentInWholeOrder
      v_e"
  using assms by blast+

lemma dm_19_10_relative_and_absolute_contingency_with_reduced_premises:
  assumes h_application: "v_canFreelyWithholdApplication v_a v_e"
    and h_dependence: "v_mustApplyCauseForEffect v_a v_e"
    and h_alternatives: "v_canFreelyWithholdApplication v_a v_e \<and> v_mustApplyCauseForEffect v_a v_e
      \<longrightarrow> v_canFailInWholeOrder v_e"
    and h_possibility: "v_canOccurInWholeOrder v_e"
    and h_contingency: "v_canOccurInWholeOrder v_e \<and> v_canFailInWholeOrder v_e \<longrightarrow>
      v_contingentInWholeOrder v_e"
  shows "v_contingentInWholeOrder v_e"
  using assms by blast

lemma dm_19_10_relative_and_absolute_contingency_recovers_contingency:
  assumes h_application: "v_canFreelyWithholdApplication v_a v_e"
    and h_dependence: "v_mustApplyCauseForEffect v_a v_e"
    and h_alternatives: "v_canFreelyWithholdApplication v_a v_e \<and> v_mustApplyCauseForEffect v_a v_e
      \<longrightarrow> v_canFailInWholeOrder v_e"
    and h_possibility: "v_canOccurInWholeOrder v_e"
    and h_contingency: "v_canOccurInWholeOrder v_e \<and> v_canFailInWholeOrder v_e \<longrightarrow>
      v_contingentInWholeOrder v_e"
  shows "v_contingentInWholeOrder v_e \<longleftrightarrow> v_canOccurInWholeOrder v_e \<and>
      v_canFailInWholeOrder v_e"
  using assms by blast

end

text \<open>DM 19.12. The original declaration is @{thm [source] CausesXIX.dm_19_12_chance_and_fortune}.\<close>
context
  fixes v_accompaniesIntendedOutcome :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_intendedBy :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_chanceFor :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_fortuneFor :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_rationalPurposiveAgent :: "'s0 \<Rightarrow> bool"
    and v_foreseenByGod :: "'s0 \<Rightarrow> bool"
    and v_a :: "'s0"
    and v_e :: "'s0"
begin

private lemma dm_19_12_chance_and_fortune_canonical_check:
  assumes h_conjunction: "v_accompaniesIntendedOutcome v_a v_e \<and> \<not> v_intendedBy v_e v_a"
    and h_chance: "v_chanceFor v_e v_a \<longleftrightarrow> v_accompaniesIntendedOutcome v_a v_e \<and> \<not>
      v_intendedBy v_e v_a"
    and h_purpose: "v_rationalPurposiveAgent v_a"
    and h_fortune: "v_fortuneFor v_e v_a \<longleftrightarrow> v_chanceFor v_e v_a \<and>
      v_rationalPurposiveAgent v_a"
    and h_providence: "v_foreseenByGod v_e"
  shows "v_fortuneFor v_e v_a \<and> v_foreseenByGod v_e"
  by (insert assms; rule CausesXIX.dm_19_12_chance_and_fortune; assumption)

lemma dm_19_12_chance_and_fortune_premise_reduction:
  assumes h_chance: "v_chanceFor v_e v_a \<longleftrightarrow> v_accompaniesIntendedOutcome v_a v_e \<and>
      \<not> v_intendedBy v_e v_a"
    and h_fortune: "v_fortuneFor v_e v_a \<longleftrightarrow> v_chanceFor v_e v_a \<and>
      v_rationalPurposiveAgent v_a"
  shows "v_accompaniesIntendedOutcome v_a v_e \<and> \<not> v_intendedBy v_e v_a \<longrightarrow> v_chanceFor
      v_e v_a"
  and "v_chanceFor v_e v_a \<and> v_rationalPurposiveAgent v_a \<longrightarrow> v_fortuneFor v_e v_a"
  using assms by blast+

lemma dm_19_12_chance_and_fortune_with_reduced_premises:
  assumes h_conjunction: "v_accompaniesIntendedOutcome v_a v_e \<and> \<not> v_intendedBy v_e v_a"
    and h_chance: "v_accompaniesIntendedOutcome v_a v_e \<and> \<not> v_intendedBy v_e v_a \<longrightarrow>
      v_chanceFor v_e v_a"
    and h_purpose: "v_rationalPurposiveAgent v_a"
    and h_fortune: "v_chanceFor v_e v_a \<and> v_rationalPurposiveAgent v_a \<longrightarrow> v_fortuneFor v_e
      v_a"
    and h_providence: "v_foreseenByGod v_e"
  shows "v_fortuneFor v_e v_a \<and> v_foreseenByGod v_e"
  using assms by blast

lemma dm_19_12_chance_and_fortune_recovers_fortune:
  assumes h_conjunction: "v_accompaniesIntendedOutcome v_a v_e \<and> \<not> v_intendedBy v_e v_a"
    and h_chance: "v_accompaniesIntendedOutcome v_a v_e \<and> \<not> v_intendedBy v_e v_a \<longrightarrow>
      v_chanceFor v_e v_a"
    and h_purpose: "v_rationalPurposiveAgent v_a"
    and h_fortune: "v_chanceFor v_e v_a \<and> v_rationalPurposiveAgent v_a \<longrightarrow> v_fortuneFor v_e
      v_a"
  shows "v_fortuneFor v_e v_a \<longleftrightarrow> v_chanceFor v_e v_a \<and> v_rationalPurposiveAgent v_a"
  using assms by blast

lemma dm_19_12_chance_and_fortune_recovers_chance:
  assumes h_conjunction: "v_accompaniesIntendedOutcome v_a v_e \<and> \<not> v_intendedBy v_e v_a"
    and h_chance: "v_accompaniesIntendedOutcome v_a v_e \<and> \<not> v_intendedBy v_e v_a \<longrightarrow>
      v_chanceFor v_e v_a"
  shows "v_chanceFor v_e v_a \<longleftrightarrow> v_accompaniesIntendedOutcome v_a v_e \<and> \<not>
      v_intendedBy v_e v_a"
  using assms by blast

end

text \<open>DM 20.5. The original declaration is @{thm [source] CausesXX.dm_20_05_novelty_of_creation}.\<close>
context
  fixes v_created :: "'s0 \<Rightarrow> bool"
    and v_receivesBeingWithoutSubject :: "'s0 \<Rightarrow> bool"
    and v_freelyProducedWithoutTemporalBeginning :: "'s0 \<Rightarrow> bool"
    and v_beginsInTime :: "'s0 \<Rightarrow> bool"
    and v_eternalByItsOwnNecessity :: "'s0 \<Rightarrow> bool"
    and v_e :: "'s0"
begin

private lemma dm_20_05_novelty_of_creation_canonical_check:
  assumes h_dependence: "v_created v_e \<longleftrightarrow> v_receivesBeingWithoutSubject v_e"
    and h_hypothesis: "v_freelyProducedWithoutTemporalBeginning v_e"
    and h_eternal: "v_freelyProducedWithoutTemporalBeginning v_e \<longrightarrow> v_receivesBeingWithoutSubject
      v_e \<and> \<not> v_beginsInTime v_e"
    and h_intrinsic: "v_eternalByItsOwnNecessity v_e \<longrightarrow> \<not> v_receivesBeingWithoutSubject v_e"
  shows "v_created v_e \<and> \<not> v_beginsInTime v_e \<and> \<not> v_eternalByItsOwnNecessity v_e"
  by (insert assms; rule CausesXX.dm_20_05_novelty_of_creation; assumption)

lemma dm_20_05_novelty_of_creation_premise_reduction:
  assumes h_dependence: "v_created v_e \<longleftrightarrow> v_receivesBeingWithoutSubject v_e"
  shows "v_receivesBeingWithoutSubject v_e \<longrightarrow> v_created v_e"
  using assms by blast+

lemma dm_20_05_novelty_of_creation_with_reduced_premises:
  assumes h_dependence: "v_receivesBeingWithoutSubject v_e \<longrightarrow> v_created v_e"
    and h_hypothesis: "v_freelyProducedWithoutTemporalBeginning v_e"
    and h_eternal: "v_freelyProducedWithoutTemporalBeginning v_e \<longrightarrow> v_receivesBeingWithoutSubject
      v_e \<and> \<not> v_beginsInTime v_e"
    and h_intrinsic: "v_eternalByItsOwnNecessity v_e \<longrightarrow> \<not> v_receivesBeingWithoutSubject v_e"
  shows "v_created v_e \<and> \<not> v_beginsInTime v_e \<and> \<not> v_eternalByItsOwnNecessity v_e"
  using assms by blast

lemma dm_20_05_novelty_of_creation_recovers_dependence:
  assumes h_dependence: "v_receivesBeingWithoutSubject v_e \<longrightarrow> v_created v_e"
    and h_hypothesis: "v_freelyProducedWithoutTemporalBeginning v_e"
    and h_eternal: "v_freelyProducedWithoutTemporalBeginning v_e \<longrightarrow> v_receivesBeingWithoutSubject
      v_e \<and> \<not> v_beginsInTime v_e"
  shows "v_created v_e \<longleftrightarrow> v_receivesBeingWithoutSubject v_e"
  using assms by blast

end

text \<open>DM 21.3. The original declaration is @{thm [source] CausesXXI.dm_21_03_created_conservers}.\<close>
context
  fixes v_subsistsAfterWithdrawal :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_needsContinuedActionOf :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_dependsOnContinuedIllumination :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_createdAccident :: "'s0 \<Rightarrow> bool"
    and v_conservedByGod :: "'s0 \<Rightarrow> bool"
    and v_substance :: "'s0"
    and v_generator :: "'s0"
    and v_light :: "'s0"
    and v_sun :: "'s0"
begin

private lemma dm_21_03_created_conservers_canonical_check:
  assumes h_substantial: "v_subsistsAfterWithdrawal v_substance v_generator"
    and h_criterion: "\<forall>v0::'s0. \<forall>v1::'s0. v_needsContinuedActionOf v0 v1 \<longrightarrow>
      \<not> v_subsistsAfterWithdrawal v0 v1"
    and h_light_rule: "v_dependsOnContinuedIllumination v_light v_sun"
    and h_illumination: "v_dependsOnContinuedIllumination v_light v_sun \<longrightarrow>
      v_needsContinuedActionOf v_light v_sun"
    and h_divine: "v_createdAccident v_light \<and> (v_createdAccident v_light \<longrightarrow>
      v_conservedByGod v_light)"
  shows "\<not> v_needsContinuedActionOf v_substance v_generator \<and> v_needsContinuedActionOf v_light v_sun
      \<and> v_conservedByGod v_light"
  by (insert assms; rule CausesXXI.dm_21_03_created_conservers; assumption)

lemma dm_21_03_created_conservers_premise_reduction:
  assumes h_criterion: "\<forall>v0::'s0. \<forall>v1::'s0. v_needsContinuedActionOf v0 v1 \<longrightarrow>
      \<not> v_subsistsAfterWithdrawal v0 v1"
  shows "v_needsContinuedActionOf v_substance v_generator \<longrightarrow> \<not> v_subsistsAfterWithdrawal
      v_substance v_generator"
  using assms by blast+

lemma dm_21_03_created_conservers_with_reduced_premises:
  assumes h_substantial: "v_subsistsAfterWithdrawal v_substance v_generator"
    and h_criterion: "v_needsContinuedActionOf v_substance v_generator \<longrightarrow> \<not>
      v_subsistsAfterWithdrawal v_substance v_generator"
    and h_light_rule: "v_dependsOnContinuedIllumination v_light v_sun"
    and h_illumination: "v_dependsOnContinuedIllumination v_light v_sun \<longrightarrow>
      v_needsContinuedActionOf v_light v_sun"
    and h_divine: "v_createdAccident v_light \<and> (v_createdAccident v_light \<longrightarrow>
      v_conservedByGod v_light)"
  shows "\<not> v_needsContinuedActionOf v_substance v_generator \<and> v_needsContinuedActionOf v_light v_sun
      \<and> v_conservedByGod v_light"
  using assms by blast

end

text \<open>DM 22.4. The original declaration is @{thm [source] CausesXXII.dm_22_04_offer_of_concurrence}.\<close>
context
  fixes v_sufficientCooperationOffered :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_actualJointAct :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_chooses :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_w :: "'s0"
    and v_a :: "'s0"
    and v_b :: "'s0"
begin

private lemma dm_22_04_offer_of_concurrence_canonical_check:
  assumes h_free_offer: "v_sufficientCooperationOffered v_w v_a \<and> v_sufficientCooperationOffered v_w v_b"
    and h_efficacy: "\<forall>v0::'s0. v_actualJointAct v_w v0 \<longleftrightarrow>
      v_sufficientCooperationOffered v_w v0 \<and> v_chooses v_w v0"
    and h_election: "v_chooses v_w v_a \<and> \<not> v_chooses v_w v_b"
  shows "v_actualJointAct v_w v_a \<and> v_sufficientCooperationOffered v_w v_b \<and> \<not> v_actualJointAct
      v_w v_b"
  by (insert assms; rule CausesXXII.dm_22_04_offer_of_concurrence; assumption)

lemma dm_22_04_offer_of_concurrence_premise_reduction:
  assumes h_efficacy: "\<forall>v0::'s0. v_actualJointAct v_w v0 \<longleftrightarrow>
      v_sufficientCooperationOffered v_w v0 \<and> v_chooses v_w v0"
  shows "(v_sufficientCooperationOffered v_w v_a \<and> v_chooses v_w v_a \<longrightarrow> v_actualJointAct v_w
      v_a) \<and> (v_actualJointAct v_w v_b \<longrightarrow> v_chooses v_w v_b)"
  using assms by blast+

lemma dm_22_04_offer_of_concurrence_with_reduced_premises:
  assumes h_free_offer: "v_sufficientCooperationOffered v_w v_a \<and> v_sufficientCooperationOffered v_w v_b"
    and h_efficacy: "(v_sufficientCooperationOffered v_w v_a \<and> v_chooses v_w v_a \<longrightarrow>
      v_actualJointAct v_w v_a) \<and> (v_actualJointAct v_w v_b \<longrightarrow> v_chooses v_w v_b)"
    and h_election: "v_chooses v_w v_a \<and> \<not> v_chooses v_w v_b"
  shows "v_actualJointAct v_w v_a \<and> v_sufficientCooperationOffered v_w v_b \<and> \<not> v_actualJointAct
      v_w v_b"
  using assms by blast

end

text \<open>DM 23.2. The original declaration is @{thm [source] CausesXXIII.dm_23_02_good_and_beneficiary}.\<close>
context
  fixes v_pursuesForItsGood :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_lovesForOwnSake :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_attractsWill :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_servesAsEnd :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_health :: "'s0"
    and v_person :: "'s0"
    and v_act :: "'s0"
begin

private lemma dm_23_02_good_and_beneficiary_canonical_check:
  assumes h_restoration: "v_pursuesForItsGood v_act v_health"
    and h_beneficiary: "v_lovesForOwnSake v_act v_person"
    and h_motive: "\<forall>v0::'s0. v_pursuesForItsGood v_act v0 \<or> v_lovesForOwnSake v_act v0
      \<longrightarrow> v_attractsWill v0 v_act"
    and h_end_role: "\<forall>v0::'s0. v_attractsWill v0 v_act \<longrightarrow> v_servesAsEnd v0 v_act"
  shows "v_servesAsEnd v_health v_act \<and> v_servesAsEnd v_person v_act"
  by (insert assms; rule CausesXXIII.dm_23_02_good_and_beneficiary; assumption)

lemma dm_23_02_good_and_beneficiary_premise_reduction:
  assumes h_motive: "\<forall>v0::'s0. v_pursuesForItsGood v_act v0 \<or> v_lovesForOwnSake v_act v0
      \<longrightarrow> v_attractsWill v0 v_act"
    and h_end_role: "\<forall>v0::'s0. v_attractsWill v0 v_act \<longrightarrow> v_servesAsEnd v0 v_act"
  shows "(v_pursuesForItsGood v_act v_health \<or> v_lovesForOwnSake v_act v_health \<longrightarrow>
      v_attractsWill v_health v_act) \<and> (v_pursuesForItsGood v_act v_person \<or> v_lovesForOwnSake v_act
      v_person \<longrightarrow> v_attractsWill v_person v_act)"
  and "(v_attractsWill v_health v_act \<longrightarrow> v_servesAsEnd v_health v_act) \<and> (v_attractsWill
      v_person v_act \<longrightarrow> v_servesAsEnd v_person v_act)"
  using assms by blast+

lemma dm_23_02_good_and_beneficiary_with_reduced_premises:
  assumes h_restoration: "v_pursuesForItsGood v_act v_health"
    and h_beneficiary: "v_lovesForOwnSake v_act v_person"
    and h_motive: "(v_pursuesForItsGood v_act v_health \<or> v_lovesForOwnSake v_act v_health \<longrightarrow>
      v_attractsWill v_health v_act) \<and> (v_pursuesForItsGood v_act v_person \<or> v_lovesForOwnSake v_act
      v_person \<longrightarrow> v_attractsWill v_person v_act)"
    and h_end_role: "(v_attractsWill v_health v_act \<longrightarrow> v_servesAsEnd v_health v_act) \<and>
      (v_attractsWill v_person v_act \<longrightarrow> v_servesAsEnd v_person v_act)"
  shows "v_servesAsEnd v_health v_act \<and> v_servesAsEnd v_person v_act"
  using assms by blast

end

text \<open>DM 23.3. The original declaration is @{thm [source] CausesXXIII.dm_23_03_effects_of_the_end}.\<close>
context
  fixes v_forSakeOf :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_attractedBy :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_explainedByEnd :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_intendedGood :: "'s0"
    and v_use :: "'s0"
    and v_choice :: "'s0"
    and v_love :: "'s0"
    and v_joy :: "'s0"
begin

private lemma dm_23_03_effects_of_the_end_canonical_check:
  assumes h_execution: "v_forSakeOf v_use v_intendedGood \<and> v_forSakeOf v_choice v_intendedGood"
    and h_affection: "v_attractedBy v_love v_intendedGood \<and> v_attractedBy v_joy v_intendedGood"
    and h_finality: "\<forall>v0::'s0. v_forSakeOf v0 v_intendedGood \<or> v_attractedBy v0 v_intendedGood
      \<longrightarrow> v_explainedByEnd v0 v_intendedGood"
  shows "v_explainedByEnd v_use v_intendedGood \<and> v_explainedByEnd v_choice v_intendedGood \<and>
      v_explainedByEnd v_love v_intendedGood \<and> v_explainedByEnd v_joy v_intendedGood"
  by (insert assms; rule CausesXXIII.dm_23_03_effects_of_the_end; assumption)

lemma dm_23_03_effects_of_the_end_premise_reduction:
  assumes h_finality: "\<forall>v0::'s0. v_forSakeOf v0 v_intendedGood \<or> v_attractedBy v0 v_intendedGood
      \<longrightarrow> v_explainedByEnd v0 v_intendedGood"
  shows "(v_forSakeOf v_use v_intendedGood \<or> v_attractedBy v_use v_intendedGood \<longrightarrow>
      v_explainedByEnd v_use v_intendedGood) \<and> (v_forSakeOf v_choice v_intendedGood \<or> v_attractedBy
      v_choice v_intendedGood \<longrightarrow> v_explainedByEnd v_choice v_intendedGood) \<and> (v_forSakeOf
      v_love v_intendedGood \<or> v_attractedBy v_love v_intendedGood \<longrightarrow> v_explainedByEnd v_love
      v_intendedGood) \<and> (v_forSakeOf v_joy v_intendedGood \<or> v_attractedBy v_joy v_intendedGood
      \<longrightarrow> v_explainedByEnd v_joy v_intendedGood)"
  using assms by blast+

lemma dm_23_03_effects_of_the_end_with_reduced_premises:
  assumes h_execution: "v_forSakeOf v_use v_intendedGood \<and> v_forSakeOf v_choice v_intendedGood"
    and h_affection: "v_attractedBy v_love v_intendedGood \<and> v_attractedBy v_joy v_intendedGood"
    and h_finality: "(v_forSakeOf v_use v_intendedGood \<or> v_attractedBy v_use v_intendedGood
      \<longrightarrow> v_explainedByEnd v_use v_intendedGood) \<and> (v_forSakeOf v_choice v_intendedGood \<or>
      v_attractedBy v_choice v_intendedGood \<longrightarrow> v_explainedByEnd v_choice v_intendedGood) \<and>
      (v_forSakeOf v_love v_intendedGood \<or> v_attractedBy v_love v_intendedGood \<longrightarrow>
      v_explainedByEnd v_love v_intendedGood) \<and> (v_forSakeOf v_joy v_intendedGood \<or> v_attractedBy v_joy
      v_intendedGood \<longrightarrow> v_explainedByEnd v_joy v_intendedGood)"
  shows "v_explainedByEnd v_use v_intendedGood \<and> v_explainedByEnd v_choice v_intendedGood \<and>
      v_explainedByEnd v_love v_intendedGood \<and> v_explainedByEnd v_joy v_intendedGood"
  using assms by blast

end

text \<open>DM 23.6. The original declaration is @{thm [source] CausesXXIII.dm_23_06_means_and_ends}.\<close>
context
  fixes v_solelyForFurtherGood :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_lovedForItselfUnder :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_canServeAsEndUnder :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_x :: "'s0"
    and v_useful :: "'s0"
    and v_valued :: "'s0"
begin

private lemma dm_23_06_means_and_ends_canonical_check:
  assumes h_means: "v_solelyForFurtherGood v_x v_useful"
    and h_borrowed: "v_solelyForFurtherGood v_x v_useful \<longrightarrow> \<not> v_lovedForItselfUnder v_x
      v_useful"
    and h_motive: "\<forall>v0::'s0. v_canServeAsEndUnder v_x v0 \<longleftrightarrow> v_lovedForItselfUnder v_x
      v0"
    and h_other_aspect: "v_lovedForItselfUnder v_x v_valued"
  shows "\<not> v_canServeAsEndUnder v_x v_useful \<and> v_canServeAsEndUnder v_x v_valued"
  by (insert assms; rule CausesXXIII.dm_23_06_means_and_ends; assumption)

lemma dm_23_06_means_and_ends_premise_reduction:
  assumes h_motive: "\<forall>v0::'s0. v_canServeAsEndUnder v_x v0 \<longleftrightarrow> v_lovedForItselfUnder
      v_x v0"
  shows "(v_canServeAsEndUnder v_x v_useful \<longrightarrow> v_lovedForItselfUnder v_x v_useful) \<and>
      (v_lovedForItselfUnder v_x v_valued \<longrightarrow> v_canServeAsEndUnder v_x v_valued)"
  using assms by blast+

lemma dm_23_06_means_and_ends_with_reduced_premises:
  assumes h_means: "v_solelyForFurtherGood v_x v_useful"
    and h_borrowed: "v_solelyForFurtherGood v_x v_useful \<longrightarrow> \<not> v_lovedForItselfUnder v_x
      v_useful"
    and h_motive: "(v_canServeAsEndUnder v_x v_useful \<longrightarrow> v_lovedForItselfUnder v_x v_useful)
      \<and> (v_lovedForItselfUnder v_x v_valued \<longrightarrow> v_canServeAsEndUnder v_x v_valued)"
    and h_other_aspect: "v_lovedForItselfUnder v_x v_valued"
  shows "\<not> v_canServeAsEndUnder v_x v_useful \<and> v_canServeAsEndUnder v_x v_valued"
  using assms by blast

end

text \<open>DM 25.1. The original declaration is @{thm [source] CausesXXV.dm_25_01_intellectual_exemplar}.\<close>
context
  fixes v_promptsFormationOfDesign :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_guidingConceptionOf :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_directsProduction :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_exemplarFor :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_explicitlyThinksAbout :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_maker :: "'s0"
    and v_image :: "'s0"
    and v_plan :: "'s0"
    and v_work :: "'s0"
begin

private lemma dm_25_01_intellectual_exemplar_canonical_check:
  assumes h_external: "v_promptsFormationOfDesign v_image v_plan"
    and h_plan_rule: "v_guidingConceptionOf v_plan v_maker \<and> v_directsProduction v_plan v_work"
    and h_criterion: "v_exemplarFor v_plan v_work \<longleftrightarrow> v_guidingConceptionOf v_plan v_maker
      \<and> v_directsProduction v_plan v_work"
    and h_reflection: "\<not> v_explicitlyThinksAbout v_maker v_plan"
  shows "v_exemplarFor v_plan v_work \<and> v_promptsFormationOfDesign v_image v_plan \<and> \<not>
      v_explicitlyThinksAbout v_maker v_plan"
  by (insert assms; rule CausesXXV.dm_25_01_intellectual_exemplar; assumption)

lemma dm_25_01_intellectual_exemplar_premise_reduction:
  assumes h_criterion: "v_exemplarFor v_plan v_work \<longleftrightarrow> v_guidingConceptionOf v_plan v_maker
      \<and> v_directsProduction v_plan v_work"
  shows "v_guidingConceptionOf v_plan v_maker \<and> v_directsProduction v_plan v_work \<longrightarrow>
      v_exemplarFor v_plan v_work"
  using assms by blast+

lemma dm_25_01_intellectual_exemplar_with_reduced_premises:
  assumes h_external: "v_promptsFormationOfDesign v_image v_plan"
    and h_plan_rule: "v_guidingConceptionOf v_plan v_maker \<and> v_directsProduction v_plan v_work"
    and h_criterion: "v_guidingConceptionOf v_plan v_maker \<and> v_directsProduction v_plan v_work
      \<longrightarrow> v_exemplarFor v_plan v_work"
    and h_reflection: "\<not> v_explicitlyThinksAbout v_maker v_plan"
  shows "v_exemplarFor v_plan v_work \<and> v_promptsFormationOfDesign v_image v_plan \<and> \<not>
      v_explicitlyThinksAbout v_maker v_plan"
  using assms by blast

lemma dm_25_01_intellectual_exemplar_recovers_criterion:
  assumes h_plan_rule: "v_guidingConceptionOf v_plan v_maker \<and> v_directsProduction v_plan v_work"
    and h_criterion: "v_guidingConceptionOf v_plan v_maker \<and> v_directsProduction v_plan v_work
      \<longrightarrow> v_exemplarFor v_plan v_work"
  shows "v_exemplarFor v_plan v_work \<longleftrightarrow> v_guidingConceptionOf v_plan v_maker \<and>
      v_directsProduction v_plan v_work"
  using assms by blast

end

text \<open>DM 26.5. The original declaration is @{thm [source] CausesXXVI.dm_26_05_alternative_total_causes}.\<close>
context
  fixes v_canSupplyFullPerfection :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_canActInAlternativeCircumstances :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_couldProduceAlone :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_a :: "'s0"
    and v_b :: "'s0"
    and v_e :: "'s0"
begin

private lemma dm_26_05_alternative_total_causes_canonical_check:
  assumes h_alternatives: "v_canSupplyFullPerfection v_a v_e \<and> v_canSupplyFullPerfection v_b v_e"
    and h_circumstances: "v_canActInAlternativeCircumstances v_a v_e \<and> v_canActInAlternativeCircumstances
      v_b v_e"
    and h_production: "\<forall>v0::'s0. v_canSupplyFullPerfection v0 v_e \<and>
      v_canActInAlternativeCircumstances v0 v_e \<longrightarrow> v_couldProduceAlone v0 v_e"
    and h_distinct: "\<not> v_a = v_b"
  shows "\<exists>v0::'s0. \<exists>v1::'s0. \<not> v0 = v1 \<and> v_couldProduceAlone v0 v_e \<and>
      v_couldProduceAlone v1 v_e"
  by (insert assms; rule CausesXXVI.dm_26_05_alternative_total_causes; assumption)

lemma dm_26_05_alternative_total_causes_premise_reduction:
  assumes h_production: "\<forall>v0::'s0. v_canSupplyFullPerfection v0 v_e \<and>
      v_canActInAlternativeCircumstances v0 v_e \<longrightarrow> v_couldProduceAlone v0 v_e"
  shows "(v_canSupplyFullPerfection v_a v_e \<and> v_canActInAlternativeCircumstances v_a v_e \<longrightarrow>
      v_couldProduceAlone v_a v_e) \<and> (v_canSupplyFullPerfection v_b v_e \<and>
      v_canActInAlternativeCircumstances v_b v_e \<longrightarrow> v_couldProduceAlone v_b v_e)"
  using assms by blast+

lemma dm_26_05_alternative_total_causes_with_reduced_premises:
  assumes h_alternatives: "v_canSupplyFullPerfection v_a v_e \<and> v_canSupplyFullPerfection v_b v_e"
    and h_circumstances: "v_canActInAlternativeCircumstances v_a v_e \<and> v_canActInAlternativeCircumstances
      v_b v_e"
    and h_production: "(v_canSupplyFullPerfection v_a v_e \<and> v_canActInAlternativeCircumstances v_a v_e
      \<longrightarrow> v_couldProduceAlone v_a v_e) \<and> (v_canSupplyFullPerfection v_b v_e \<and>
      v_canActInAlternativeCircumstances v_b v_e \<longrightarrow> v_couldProduceAlone v_b v_e)"
    and h_distinct: "\<not> v_a = v_b"
  shows "\<exists>v0::'s0. \<exists>v1::'s0. \<not> v0 = v1 \<and> v_couldProduceAlone v0 v_e \<and>
      v_couldProduceAlone v1 v_e"
  using assms by blast

end

text \<open>DM 27.2. The original declaration is @{thm [source] CausesXXVII.dm_27_02_reciprocal_causes}.\<close>
context
  fixes v_movesToAct :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_realizes :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_priorIn :: "'s0 \<Rightarrow> 's0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_intendedGood :: "'s0"
    and v_agent :: "'s0"
    and v_intention :: "'s0"
    and v_execution :: "'s0"
begin

private lemma dm_27_02_reciprocal_causes_canonical_check:
  assumes h_finality: "v_movesToAct v_intendedGood v_agent"
    and h_efficiency: "v_realizes v_agent v_intendedGood"
    and h_first: "v_movesToAct v_intendedGood v_agent \<longrightarrow> v_priorIn v_intendedGood v_agent
      v_intention"
    and h_second: "v_realizes v_agent v_intendedGood \<longrightarrow> v_priorIn v_agent v_intendedGood
      v_execution"
    and h_asymmetry: "\<forall>v0::'s0. v_priorIn v_intendedGood v_agent v0 \<longrightarrow> \<not> v_priorIn
      v_agent v_intendedGood v0"
  shows "v_priorIn v_intendedGood v_agent v_intention \<and> v_priorIn v_agent v_intendedGood v_execution \<and>
      \<not> v_intention = v_execution"
  by (insert assms; rule CausesXXVII.dm_27_02_reciprocal_causes; assumption)

lemma dm_27_02_reciprocal_causes_premise_reduction:
  assumes h_asymmetry: "\<forall>v0::'s0. v_priorIn v_intendedGood v_agent v0 \<longrightarrow> \<not> v_priorIn
      v_agent v_intendedGood v0"
  shows "v_priorIn v_intendedGood v_agent v_intention \<longrightarrow> \<not> v_priorIn v_agent v_intendedGood
      v_intention"
  using assms by blast+

lemma dm_27_02_reciprocal_causes_with_reduced_premises:
  assumes h_finality: "v_movesToAct v_intendedGood v_agent"
    and h_efficiency: "v_realizes v_agent v_intendedGood"
    and h_first: "v_movesToAct v_intendedGood v_agent \<longrightarrow> v_priorIn v_intendedGood v_agent
      v_intention"
    and h_second: "v_realizes v_agent v_intendedGood \<longrightarrow> v_priorIn v_agent v_intendedGood
      v_execution"
    and h_asymmetry: "v_priorIn v_intendedGood v_agent v_intention \<longrightarrow> \<not> v_priorIn v_agent
      v_intendedGood v_intention"
  shows "v_priorIn v_intendedGood v_agent v_intention \<and> v_priorIn v_agent v_intendedGood v_execution \<and>
      \<not> v_intention = v_execution"
  using assms by metis

end

text \<open>DM 28.3. The original declaration is @{thm [source] Substances28.intrinsic_but_ordered_attribution}.\<close>
context
  fixes v_ExistsIntrinsically :: "'s0 \<Rightarrow> bool"
    and v_DependsForExistenceOn :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_g :: "'s0"
    and v_c :: "'s0"
begin

private lemma intrinsic_but_ordered_attribution_canonical_check:
  assumes h_source_exists: "v_ExistsIntrinsically v_g"
    and h_creature_exists: "v_ExistsIntrinsically v_c"
    and h_creature_depends: "v_DependsForExistenceOn v_c v_g"
    and h_source_independent: "\<forall>v0::'s0. \<not> v_DependsForExistenceOn v_g v0"
  shows "(v_ExistsIntrinsically v_g \<and> v_ExistsIntrinsically v_c) \<and> v_DependsForExistenceOn v_c v_g
      \<and> \<not> v_DependsForExistenceOn v_g v_c"
  by (insert assms; rule Substances28.intrinsic_but_ordered_attribution; assumption)

lemma intrinsic_but_ordered_attribution_premise_reduction:
  assumes h_source_independent: "\<forall>v0::'s0. \<not> v_DependsForExistenceOn v_g v0"
  shows "\<not> v_DependsForExistenceOn v_g v_c"
  using assms by blast+

lemma intrinsic_but_ordered_attribution_with_reduced_premises:
  assumes h_source_exists: "v_ExistsIntrinsically v_g"
    and h_creature_exists: "v_ExistsIntrinsically v_c"
    and h_creature_depends: "v_DependsForExistenceOn v_c v_g"
    and h_source_independent: "\<not> v_DependsForExistenceOn v_g v_c"
  shows "(v_ExistsIntrinsically v_g \<and> v_ExistsIntrinsically v_c) \<and> v_DependsForExistenceOn v_c v_g
      \<and> \<not> v_DependsForExistenceOn v_g v_c"
  using assms by blast

end

text \<open>DM 30.9. The original declaration is @{thm [source] Substances30.free_termination_without_intrinsic_change}.\<close>
context
  fixes v_IntrinsicActInScenario :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_ChoiceInScenarioIncludes :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_u :: "'s0"
    and v_v :: "'s0"
    and v_a :: "'s0"
    and v_c :: "'s0"
begin

private lemma free_termination_without_intrinsic_change_canonical_check:
  assumes h_act_in_each_case: "\<forall>v0::'s0. v_IntrinsicActInScenario v0 v_a"
    and h_chosen_in_one_case: "v_ChoiceInScenarioIncludes v_u v_c"
    and h_omitted_in_other_case: "\<not> v_ChoiceInScenarioIncludes v_v v_c"
    and h_unique_intrinsic_act: "\<forall>v0::'s0. \<forall>v1::'s0. v_IntrinsicActInScenario v0 v1
      \<longrightarrow> v1 = v_a"
  shows "(v_IntrinsicActInScenario v_u v_a \<and> v_IntrinsicActInScenario v_v v_a) \<and>
      (v_ChoiceInScenarioIncludes v_u v_c \<and> \<not> v_ChoiceInScenarioIncludes v_v v_c) \<and>
      (\<forall>v0::'s0. \<forall>v1::'s0. v_IntrinsicActInScenario v_u v0 \<longrightarrow>
      v_IntrinsicActInScenario v_v v1 \<longrightarrow> v0 = v1)"
  by (insert assms; rule Substances30.free_termination_without_intrinsic_change; assumption)

lemma free_termination_without_intrinsic_change_premise_reduction:
  assumes h_act_in_each_case: "\<forall>v0::'s0. v_IntrinsicActInScenario v0 v_a"
    and h_unique_intrinsic_act: "\<forall>v0::'s0. \<forall>v1::'s0. v_IntrinsicActInScenario v0 v1
      \<longrightarrow> v1 = v_a"
  shows "v_IntrinsicActInScenario v_u v_a \<and> v_IntrinsicActInScenario v_v v_a"
  and "(\<forall>v0::'s0. v_IntrinsicActInScenario v_u v0 \<longrightarrow> v0 = v_a) \<and> (\<forall>v0::'s0.
      v_IntrinsicActInScenario v_v v0 \<longrightarrow> v0 = v_a)"
  using assms by blast+

lemma free_termination_without_intrinsic_change_with_reduced_premises:
  assumes h_act_in_each_case: "v_IntrinsicActInScenario v_u v_a \<and> v_IntrinsicActInScenario v_v v_a"
    and h_chosen_in_one_case: "v_ChoiceInScenarioIncludes v_u v_c"
    and h_omitted_in_other_case: "\<not> v_ChoiceInScenarioIncludes v_v v_c"
    and h_unique_intrinsic_act: "(\<forall>v0::'s0. v_IntrinsicActInScenario v_u v0 \<longrightarrow> v0 = v_a)
      \<and> (\<forall>v0::'s0. v_IntrinsicActInScenario v_v v0 \<longrightarrow> v0 = v_a)"
  shows "(v_IntrinsicActInScenario v_u v_a \<and> v_IntrinsicActInScenario v_v v_a) \<and>
      (v_ChoiceInScenarioIncludes v_u v_c \<and> \<not> v_ChoiceInScenarioIncludes v_v v_c) \<and>
      (\<forall>v0::'s0. \<forall>v1::'s0. v_IntrinsicActInScenario v_u v0 \<longrightarrow>
      v_IntrinsicActInScenario v_v v1 \<longrightarrow> v0 = v1)"
  using assms by metis

end

text \<open>DM 30.14. The original declaration is @{thm [source] Substances30.self_sufficient_intellectual_life}.\<close>
context
  fixes v_UnderstandsItself :: "'s0 \<Rightarrow> bool"
    and v_EngagesInIntellectualActivity :: "'s0 \<Rightarrow> bool"
    and v_FullyActualWithoutReceptivePotential :: "'s0 \<Rightarrow> bool"
    and v_IntellectualInItsVeryNature :: "'s0 \<Rightarrow> bool"
    and v_SupremeGood :: "'s0 \<Rightarrow> bool"
    and v_NeedsForCompleteHappiness :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_g :: "'s0"
begin

private lemma self_sufficient_intellectual_life_canonical_check:
  assumes h_self_knowledge: "v_UnderstandsItself v_g"
    and h_understanding_is_living: "\<forall>v0::'s0. v_UnderstandsItself v0 \<longrightarrow>
      v_EngagesInIntellectualActivity v0"
    and h_simplicity_of_understanding: "\<forall>v0::'s0. v_EngagesInIntellectualActivity v0 \<longrightarrow>
      v_FullyActualWithoutReceptivePotential v0 \<longrightarrow> v_IntellectualInItsVeryNature v0"
    and h_no_unrealized_capacity: "v_FullyActualWithoutReceptivePotential v_g"
    and h_self_sufficiency: "\<forall>v0::'s0. v_SupremeGood v0 \<longrightarrow> \<not> (\<exists>v1::'s0.
      v_NeedsForCompleteHappiness v0 v1)"
    and h_supreme_goodness: "v_SupremeGood v_g"
  shows "v_IntellectualInItsVeryNature v_g \<and> \<not> (\<exists>v0::'s0. v_NeedsForCompleteHappiness v_g v0)"
  by (insert assms; rule Substances30.self_sufficient_intellectual_life; assumption)

lemma self_sufficient_intellectual_life_premise_reduction:
  assumes h_understanding_is_living: "\<forall>v0::'s0. v_UnderstandsItself v0 \<longrightarrow>
      v_EngagesInIntellectualActivity v0"
    and h_simplicity_of_understanding: "\<forall>v0::'s0. v_EngagesInIntellectualActivity v0 \<longrightarrow>
      v_FullyActualWithoutReceptivePotential v0 \<longrightarrow> v_IntellectualInItsVeryNature v0"
    and h_self_sufficiency: "\<forall>v0::'s0. v_SupremeGood v0 \<longrightarrow> \<not> (\<exists>v1::'s0.
      v_NeedsForCompleteHappiness v0 v1)"
  shows "v_UnderstandsItself v_g \<longrightarrow> v_EngagesInIntellectualActivity v_g"
  and "v_EngagesInIntellectualActivity v_g \<longrightarrow> v_FullyActualWithoutReceptivePotential v_g
      \<longrightarrow> v_IntellectualInItsVeryNature v_g"
  and "v_SupremeGood v_g \<longrightarrow> \<not> (\<exists>v0::'s0. v_NeedsForCompleteHappiness v_g v0)"
  using assms by blast+

lemma self_sufficient_intellectual_life_with_reduced_premises:
  assumes h_self_knowledge: "v_UnderstandsItself v_g"
    and h_understanding_is_living: "v_UnderstandsItself v_g \<longrightarrow> v_EngagesInIntellectualActivity
      v_g"
    and h_simplicity_of_understanding: "v_EngagesInIntellectualActivity v_g \<longrightarrow>
      v_FullyActualWithoutReceptivePotential v_g \<longrightarrow> v_IntellectualInItsVeryNature v_g"
    and h_no_unrealized_capacity: "v_FullyActualWithoutReceptivePotential v_g"
    and h_self_sufficiency: "v_SupremeGood v_g \<longrightarrow> \<not> (\<exists>v0::'s0.
      v_NeedsForCompleteHappiness v_g v0)"
    and h_supreme_goodness: "v_SupremeGood v_g"
  shows "v_IntellectualInItsVeryNature v_g \<and> \<not> (\<exists>v0::'s0. v_NeedsForCompleteHappiness v_g v0)"
  using assms by blast

end

text \<open>DM 30.16. The original declaration is @{thm [source] Substances30.necessary_self_love_and_free_creaturely_objects}.\<close>
context
  fixes v_SupremeGood :: "'s0 \<Rightarrow> bool"
    and v_Creature :: "'s0 \<Rightarrow> bool"
    and v_NecessarilyLoves :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_RequiredForCompleteHappinessOf :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_NecessarilyWillsProduction :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_g :: "'s0"
begin

private lemma necessary_self_love_and_free_creaturely_objects_canonical_check:
  assumes h_supreme_goodness: "v_SupremeGood v_g"
    and h_necessary_self_love: "\<forall>v0::'s0. v_SupremeGood v0 \<longrightarrow> v_NecessarilyLoves v0 v0"
    and h_no_creature_required: "\<forall>v0::'s0. v_Creature v0 \<longrightarrow> \<not>
      v_RequiredForCompleteHappinessOf v0 v_g"
    and h_necessity_requires_good: "\<forall>v0::'s0. v_Creature v0 \<longrightarrow>
      v_NecessarilyWillsProduction v_g v0 \<longrightarrow> v_RequiredForCompleteHappinessOf v0 v_g"
  shows "v_NecessarilyLoves v_g v_g \<and> (\<forall>v0::'s0. v_Creature v0 \<longrightarrow> \<not>
      v_NecessarilyWillsProduction v_g v0)"
  by (insert assms; rule Substances30.necessary_self_love_and_free_creaturely_objects; assumption)

lemma necessary_self_love_and_free_creaturely_objects_premise_reduction:
  assumes h_necessary_self_love: "\<forall>v0::'s0. v_SupremeGood v0 \<longrightarrow> v_NecessarilyLoves v0 v0"
  shows "v_SupremeGood v_g \<longrightarrow> v_NecessarilyLoves v_g v_g"
  using assms by blast+

lemma necessary_self_love_and_free_creaturely_objects_with_reduced_premises:
  assumes h_supreme_goodness: "v_SupremeGood v_g"
    and h_necessary_self_love: "v_SupremeGood v_g \<longrightarrow> v_NecessarilyLoves v_g v_g"
    and h_no_creature_required: "\<forall>v0::'s0. v_Creature v0 \<longrightarrow> \<not>
      v_RequiredForCompleteHappinessOf v0 v_g"
    and h_necessity_requires_good: "\<forall>v0::'s0. v_Creature v0 \<longrightarrow>
      v_NecessarilyWillsProduction v_g v0 \<longrightarrow> v_RequiredForCompleteHappinessOf v0 v_g"
  shows "v_NecessarilyLoves v_g v_g \<and> (\<forall>v0::'s0. v_Creature v0 \<longrightarrow> \<not>
      v_NecessarilyWillsProduction v_g v0)"
  using assms by blast

end

text \<open>DM 31.4. The original declaration is @{thm [source] Substances31.the_intrinsic_act_is_existence}.\<close>
context
  fixes v_ConstitutesActualEssence :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_ActuallyExistsInVirtueOf :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_a :: "'s0"
    and v_e :: "'s0"
    and v_x :: "'s0"
begin

private lemma the_intrinsic_act_is_existence_canonical_check:
  assumes h_identity_with_entity: "v_ConstitutesActualEssence v_a v_x \<longrightarrow> v_a = v_x"
    and h_actuality_in_its_own_right: "v_ConstitutesActualEssence v_a v_x \<longrightarrow>
      v_ActuallyExistsInVirtueOf v_x v_a"
    and h_uniqueness_of_existence: "\<forall>v0::'s0. v_ActuallyExistsInVirtueOf v_x v0 \<longrightarrow> v0 =
      v_e"
    and h_actual_constitution: "v_ConstitutesActualEssence v_a v_x"
  shows "v_a = v_x \<and> v_a = v_e"
  by (insert assms; rule Substances31.the_intrinsic_act_is_existence; assumption)

lemma the_intrinsic_act_is_existence_premise_reduction:
  assumes h_uniqueness_of_existence: "\<forall>v0::'s0. v_ActuallyExistsInVirtueOf v_x v0 \<longrightarrow> v0 =
      v_e"
  shows "v_ActuallyExistsInVirtueOf v_x v_a \<longrightarrow> v_a = v_e"
  using assms by blast+

lemma the_intrinsic_act_is_existence_with_reduced_premises:
  assumes h_identity_with_entity: "v_ConstitutesActualEssence v_a v_x \<longrightarrow> v_a = v_x"
    and h_actuality_in_its_own_right: "v_ConstitutesActualEssence v_a v_x \<longrightarrow>
      v_ActuallyExistsInVirtueOf v_x v_a"
    and h_uniqueness_of_existence: "v_ActuallyExistsInVirtueOf v_x v_a \<longrightarrow> v_a = v_e"
    and h_actual_constitution: "v_ConstitutesActualEssence v_a v_x"
  shows "v_a = v_x \<and> v_a = v_e"
  using assms by metis

end

text \<open>DM 31.6. The original declaration is @{thm [source] Substances31.distinct_accounts_of_one_actuality}.\<close>
context
  fixes v_RepresentsWhatSomethingIs :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_AssertsActuality :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_AbstractsFromExistence :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_e :: "'s0"
    and v_a :: "'s0"
    and v_x :: "'s0"
    and v_c :: "'s0"
begin

private lemma distinct_accounts_of_one_actuality_canonical_check:
  assumes h_essence_identity: "v_e = v_x"
    and h_existence_identity: "v_a = v_x"
    and h_grasps_nature: "v_RepresentsWhatSomethingIs v_c v_x"
    and h_leaves_existence_open: "\<not> v_AssertsActuality v_c v_x"
    and h_abstraction_condition: "\<forall>v0::'s0. v_RepresentsWhatSomethingIs v0 v_x \<longrightarrow> \<not>
      v_AssertsActuality v0 v_x \<longrightarrow> v_AbstractsFromExistence v0 v_x"
  shows "v_e = v_a \<and> (\<exists>v0::'s0. v_AbstractsFromExistence v0 v_x)"
  by (insert assms; rule Substances31.distinct_accounts_of_one_actuality; assumption)

lemma distinct_accounts_of_one_actuality_premise_reduction:
  assumes h_abstraction_condition: "\<forall>v0::'s0. v_RepresentsWhatSomethingIs v0 v_x \<longrightarrow>
      \<not> v_AssertsActuality v0 v_x \<longrightarrow> v_AbstractsFromExistence v0 v_x"
  shows "v_RepresentsWhatSomethingIs v_c v_x \<longrightarrow> \<not> v_AssertsActuality v_c v_x
      \<longrightarrow> v_AbstractsFromExistence v_c v_x"
  using assms by blast+

lemma distinct_accounts_of_one_actuality_with_reduced_premises:
  assumes h_essence_identity: "v_e = v_x"
    and h_existence_identity: "v_a = v_x"
    and h_grasps_nature: "v_RepresentsWhatSomethingIs v_c v_x"
    and h_leaves_existence_open: "\<not> v_AssertsActuality v_c v_x"
    and h_abstraction_condition: "v_RepresentsWhatSomethingIs v_c v_x \<longrightarrow> \<not>
      v_AssertsActuality v_c v_x \<longrightarrow> v_AbstractsFromExistence v_c v_x"
  shows "v_e = v_a \<and> (\<exists>v0::'s0. v_AbstractsFromExistence v0 v_x)"
  using assms by metis

end

text \<open>DM 31.9. The original declaration is @{thm [source] Substances31.secondary_agents_give_existence}.\<close>
context
  fixes v_Generates :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_DirectlyProduces :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_ExistenceOf :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_CoactsInProductionBy :: "'s0 \<Rightarrow> 's0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_a :: "'s0"
    and v_x :: "'s0"
    and v_e :: "'s0"
    and v_g :: "'s0"
begin

private lemma secondary_agents_give_existence_canonical_check:
  assumes h_generation_produces: "v_Generates v_a v_x \<longrightarrow> v_DirectlyProduces v_a v_x"
    and h_generation: "v_Generates v_a v_x"
    and h_identity_with_entity: "v_ExistenceOf v_e v_x \<longrightarrow> v_e = v_x"
    and h_existence_of_effect: "v_ExistenceOf v_e v_x"
    and h_divine_cooperation: "\<forall>v0::'s0. v_DirectlyProduces v_a v0 \<longrightarrow>
      v_CoactsInProductionBy v_g v_a v0"
  shows "v_DirectlyProduces v_a v_e \<and> v_CoactsInProductionBy v_g v_a v_e"
  by (insert assms; rule Substances31.secondary_agents_give_existence; assumption)

lemma secondary_agents_give_existence_premise_reduction:
  assumes h_divine_cooperation: "\<forall>v0::'s0. v_DirectlyProduces v_a v0 \<longrightarrow>
      v_CoactsInProductionBy v_g v_a v0"
  shows "v_DirectlyProduces v_a v_x \<longrightarrow> v_CoactsInProductionBy v_g v_a v_x"
  using assms by blast+

lemma secondary_agents_give_existence_with_reduced_premises:
  assumes h_generation_produces: "v_Generates v_a v_x \<longrightarrow> v_DirectlyProduces v_a v_x"
    and h_generation: "v_Generates v_a v_x"
    and h_identity_with_entity: "v_ExistenceOf v_e v_x \<longrightarrow> v_e = v_x"
    and h_existence_of_effect: "v_ExistenceOf v_e v_x"
    and h_divine_cooperation: "v_DirectlyProduces v_a v_x \<longrightarrow> v_CoactsInProductionBy v_g v_a v_x"
  shows "v_DirectlyProduces v_a v_e \<and> v_CoactsInProductionBy v_g v_a v_e"
  using assms by metis

end

text \<open>DM 32.2. The original declaration is @{thm [source] Substances32.the_priority_internal_to_attribution}.\<close>
context
  fixes v_RealAccidentOf :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_DependsByNatureOnBearer :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_ExistsIntrinsically :: "'s0 \<Rightarrow> bool"
    and v_a :: "'s0"
    and v_s :: "'s0"
begin

private lemma the_priority_internal_to_attribution_canonical_check:
  assumes h_accident_of_bearer: "v_RealAccidentOf v_a v_s"
    and h_intrinsic_being_and_orientation: "\<forall>v0::'s0. \<forall>v1::'s0. v_RealAccidentOf v0 v1
      \<longrightarrow> v_ExistsIntrinsically v0 \<and> v_DependsByNatureOnBearer v0 v1"
    and h_dependence_asymmetric: "\<forall>v0::'s0. \<forall>v1::'s0. v_DependsByNatureOnBearer v0 v1
      \<longrightarrow> \<not> v_DependsByNatureOnBearer v1 v0"
    and h_bearer_exists: "v_ExistsIntrinsically v_s"
  shows "(v_ExistsIntrinsically v_a \<and> v_ExistsIntrinsically v_s) \<and> v_DependsByNatureOnBearer v_a v_s
      \<and> \<not> v_DependsByNatureOnBearer v_s v_a"
  by (insert assms; rule Substances32.the_priority_internal_to_attribution; assumption)

lemma the_priority_internal_to_attribution_premise_reduction:
  assumes h_intrinsic_being_and_orientation: "\<forall>v0::'s0. \<forall>v1::'s0. v_RealAccidentOf v0 v1
      \<longrightarrow> v_ExistsIntrinsically v0 \<and> v_DependsByNatureOnBearer v0 v1"
    and h_dependence_asymmetric: "\<forall>v0::'s0. \<forall>v1::'s0. v_DependsByNatureOnBearer v0 v1
      \<longrightarrow> \<not> v_DependsByNatureOnBearer v1 v0"
  shows "v_RealAccidentOf v_a v_s \<longrightarrow> v_ExistsIntrinsically v_a \<and> v_DependsByNatureOnBearer
      v_a v_s"
  and "v_DependsByNatureOnBearer v_a v_s \<longrightarrow> \<not> v_DependsByNatureOnBearer v_s v_a"
  using assms by blast+

lemma the_priority_internal_to_attribution_with_reduced_premises:
  assumes h_accident_of_bearer: "v_RealAccidentOf v_a v_s"
    and h_intrinsic_being_and_orientation: "v_RealAccidentOf v_a v_s \<longrightarrow> v_ExistsIntrinsically v_a
      \<and> v_DependsByNatureOnBearer v_a v_s"
    and h_dependence_asymmetric: "v_DependsByNatureOnBearer v_a v_s \<longrightarrow> \<not>
      v_DependsByNatureOnBearer v_s v_a"
    and h_bearer_exists: "v_ExistsIntrinsically v_s"
  shows "(v_ExistsIntrinsically v_a \<and> v_ExistsIntrinsically v_s) \<and> v_DependsByNatureOnBearer v_a v_s
      \<and> \<not> v_DependsByNatureOnBearer v_s v_a"
  using assms by blast

end

text \<open>DM 33.1. The original declaration is @{thm [source] Substances33.two_respects_of_substantial_completeness}.\<close>
context
  fixes v_GenusOrSpecies :: "'s0 \<Rightarrow> bool"
    and v_DesignatesAWholeIndividual :: "'s0 \<Rightarrow> bool"
    and v_DenotesAWholeInPredication :: "'s0 \<Rightarrow> bool"
    and v_SpecificDifference :: "'s0 \<Rightarrow> bool"
    and v_DesignatesOnlyAConstituent :: "'s0 \<Rightarrow> bool"
    and v_k :: "'s0"
    and v_d :: "'s0"
begin

private lemma two_respects_of_substantial_completeness_canonical_check:
  assumes h_kind_term: "v_GenusOrSpecies v_k"
    and h_kinds_designate_wholes: "\<forall>v0::'s0. v_GenusOrSpecies v0 \<longrightarrow>
      v_DesignatesAWholeIndividual v0"
    and h_whole_criterion: "\<forall>v0::'s0. v_DesignatesAWholeIndividual v0 \<longrightarrow>
      v_DenotesAWholeInPredication v0"
    and h_differentiating_feature: "v_SpecificDifference v_d"
    and h_difference_is_partial: "\<forall>v0::'s0. v_SpecificDifference v0 \<longrightarrow>
      v_DesignatesOnlyAConstituent v0"
    and h_partiality_excludes_completeness: "\<forall>v0::'s0. v_DesignatesOnlyAConstituent v0 \<longrightarrow>
      \<not> v_DenotesAWholeInPredication v0"
  shows "v_DenotesAWholeInPredication v_k \<and> \<not> v_DenotesAWholeInPredication v_d"
  by (insert assms; rule Substances33.two_respects_of_substantial_completeness; assumption)

lemma two_respects_of_substantial_completeness_premise_reduction:
  assumes h_kinds_designate_wholes: "\<forall>v0::'s0. v_GenusOrSpecies v0 \<longrightarrow>
      v_DesignatesAWholeIndividual v0"
    and h_whole_criterion: "\<forall>v0::'s0. v_DesignatesAWholeIndividual v0 \<longrightarrow>
      v_DenotesAWholeInPredication v0"
    and h_difference_is_partial: "\<forall>v0::'s0. v_SpecificDifference v0 \<longrightarrow>
      v_DesignatesOnlyAConstituent v0"
    and h_partiality_excludes_completeness: "\<forall>v0::'s0. v_DesignatesOnlyAConstituent v0 \<longrightarrow>
      \<not> v_DenotesAWholeInPredication v0"
  shows "v_GenusOrSpecies v_k \<longrightarrow> v_DesignatesAWholeIndividual v_k"
  and "v_DesignatesAWholeIndividual v_k \<longrightarrow> v_DenotesAWholeInPredication v_k"
  and "v_SpecificDifference v_d \<longrightarrow> v_DesignatesOnlyAConstituent v_d"
  and "v_DesignatesOnlyAConstituent v_d \<longrightarrow> \<not> v_DenotesAWholeInPredication v_d"
  using assms by blast+

lemma two_respects_of_substantial_completeness_with_reduced_premises:
  assumes h_kind_term: "v_GenusOrSpecies v_k"
    and h_kinds_designate_wholes: "v_GenusOrSpecies v_k \<longrightarrow> v_DesignatesAWholeIndividual v_k"
    and h_whole_criterion: "v_DesignatesAWholeIndividual v_k \<longrightarrow> v_DenotesAWholeInPredication v_k"
    and h_differentiating_feature: "v_SpecificDifference v_d"
    and h_difference_is_partial: "v_SpecificDifference v_d \<longrightarrow> v_DesignatesOnlyAConstituent v_d"
    and h_partiality_excludes_completeness: "v_DesignatesOnlyAConstituent v_d \<longrightarrow> \<not>
      v_DenotesAWholeInPredication v_d"
  shows "v_DenotesAWholeInPredication v_k \<and> \<not> v_DenotesAWholeInPredication v_d"
  using assms by blast

end

text \<open>DM 33.2. The original declaration is @{thm [source] Substances33.priority_of_singular_substances}.\<close>
context
  fixes v_ImmediatelySubsists :: "'s0 \<Rightarrow> bool"
    and v_Singular :: "'s0 \<Rightarrow> bool"
    and v_SecondSubstance :: "'s0 \<Rightarrow> bool"
    and v_ActuallyRealized :: "'s0 \<Rightarrow> bool"
    and v_Instantiates :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_k :: "'s0"
begin

private lemma priority_of_singular_substances_canonical_check:
  assumes h_individuals_subsist: "\<forall>v0::'s0. v_ImmediatelySubsists v0 \<longrightarrow> v_Singular v0"
    and h_kinds_are_general: "\<forall>v0::'s0. v_SecondSubstance v0 \<longrightarrow> \<not> v_Singular v0"
    and h_substantial_kind: "v_SecondSubstance v_k"
    and h_realization_requires_instance: "\<forall>v0::'s0. v_SecondSubstance v0 \<longrightarrow>
      v_ActuallyRealized v0 \<longrightarrow> (\<exists>v1::'s0. v_Singular v1 \<and> v_Instantiates v1 v0)"
  shows "\<not> v_ImmediatelySubsists v_k \<and> (v_ActuallyRealized v_k \<longrightarrow> (\<exists>v0::'s0.
      v_Singular v0 \<and> v_Instantiates v0 v_k))"
  by (insert assms; rule Substances33.priority_of_singular_substances; assumption)

lemma priority_of_singular_substances_premise_reduction:
  assumes h_individuals_subsist: "\<forall>v0::'s0. v_ImmediatelySubsists v0 \<longrightarrow> v_Singular v0"
    and h_kinds_are_general: "\<forall>v0::'s0. v_SecondSubstance v0 \<longrightarrow> \<not> v_Singular v0"
    and h_realization_requires_instance: "\<forall>v0::'s0. v_SecondSubstance v0 \<longrightarrow>
      v_ActuallyRealized v0 \<longrightarrow> (\<exists>v1::'s0. v_Singular v1 \<and> v_Instantiates v1 v0)"
  shows "v_ImmediatelySubsists v_k \<longrightarrow> v_Singular v_k"
  and "v_SecondSubstance v_k \<longrightarrow> \<not> v_Singular v_k"
  and "v_SecondSubstance v_k \<longrightarrow> v_ActuallyRealized v_k \<longrightarrow> (\<exists>v0::'s0.
      v_Singular v0 \<and> v_Instantiates v0 v_k)"
  using assms by blast+

lemma priority_of_singular_substances_with_reduced_premises:
  assumes h_individuals_subsist: "v_ImmediatelySubsists v_k \<longrightarrow> v_Singular v_k"
    and h_kinds_are_general: "v_SecondSubstance v_k \<longrightarrow> \<not> v_Singular v_k"
    and h_substantial_kind: "v_SecondSubstance v_k"
    and h_realization_requires_instance: "v_SecondSubstance v_k \<longrightarrow> v_ActuallyRealized v_k
      \<longrightarrow> (\<exists>v0::'s0. v_Singular v0 \<and> v_Instantiates v0 v_k)"
  shows "\<not> v_ImmediatelySubsists v_k \<and> (v_ActuallyRealized v_k \<longrightarrow> (\<exists>v0::'s0.
      v_Singular v0 \<and> v_Instantiates v0 v_k))"
  using assms by blast

end

text \<open>DM 34.2. The original declaration is @{thm [source] Substances34.subsistence_adds_a_positive_determination}.\<close>
context
  fixes v_NatureAt :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_OwnSubsistenceAt :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_ConstitutesSubsistenceOfNature :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_PositiveConstitutingFeature :: "'s0 \<Rightarrow> bool"
    and v_n :: "'s0"
    and v_m :: "'s0"
    and v_w :: "'s0"
begin

private lemma subsistence_adds_a_positive_determination_canonical_check:
  assumes h_nature_present: "v_NatureAt v_n v_w"
    and h_own_subsistence_absent: "\<not> v_OwnSubsistenceAt v_m v_w"
    and h_identity_requires_coexistence: "v_m = v_n \<longrightarrow> v_NatureAt v_n v_w \<longrightarrow>
      v_OwnSubsistenceAt v_m v_w"
    and h_constitutes_subjecthood: "v_ConstitutesSubsistenceOfNature v_m v_n"
    and h_positive_contribution: "\<forall>v0::'s0. \<forall>v1::'s0. v_ConstitutesSubsistenceOfNature v0 v1
      \<longrightarrow> v_PositiveConstitutingFeature v0"
  shows "\<not> v_m = v_n \<and> v_PositiveConstitutingFeature v_m"
  by (insert assms; rule Substances34.subsistence_adds_a_positive_determination; assumption)

lemma subsistence_adds_a_positive_determination_premise_reduction:
  assumes h_positive_contribution: "\<forall>v0::'s0. \<forall>v1::'s0. v_ConstitutesSubsistenceOfNature v0 v1
      \<longrightarrow> v_PositiveConstitutingFeature v0"
  shows "v_ConstitutesSubsistenceOfNature v_m v_n \<longrightarrow> v_PositiveConstitutingFeature v_m"
  using assms by blast+

lemma subsistence_adds_a_positive_determination_with_reduced_premises:
  assumes h_nature_present: "v_NatureAt v_n v_w"
    and h_own_subsistence_absent: "\<not> v_OwnSubsistenceAt v_m v_w"
    and h_identity_requires_coexistence: "v_m = v_n \<longrightarrow> v_NatureAt v_n v_w \<longrightarrow>
      v_OwnSubsistenceAt v_m v_w"
    and h_constitutes_subjecthood: "v_ConstitutesSubsistenceOfNature v_m v_n"
    and h_positive_contribution: "v_ConstitutesSubsistenceOfNature v_m v_n \<longrightarrow>
      v_PositiveConstitutingFeature v_m"
  shows "\<not> v_m = v_n \<and> v_PositiveConstitutingFeature v_m"
  using assms by metis

end

text \<open>DM 34.3. The original declaration is @{thm [source] Substances34.individuality_and_accidents_do_not_supply_personality}.\<close>
context
  fixes v_SpiritualIndividual :: "'s0 \<Rightarrow> bool"
    and v_IndividuatedAt :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_PersonallySustainedByAnotherAt :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_HasOwnPersonalSubsistenceAt :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_NonessentialFeatureOf :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_PresupposesIndividualSubject :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_ConstitutesIndividualSubject :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_n :: "'s0"
    and v_w :: "'s0"
begin

private lemma individuality_and_accidents_do_not_supply_personality_canonical_check:
  assumes h_spiritual_nature: "v_SpiritualIndividual v_n"
    and h_individual_identity: "v_IndividuatedAt v_n v_w"
    and h_subsistence_in_another: "v_PersonallySustainedByAnotherAt v_n v_w"
    and h_assumption_excludes_own_personhood: "\<forall>v0::'s0. \<forall>v1::'s0.
      v_PersonallySustainedByAnotherAt v0 v1 \<longrightarrow> \<not> v_HasOwnPersonalSubsistenceAt v0 v1"
    and h_accident_requires_subject: "\<forall>v0::'s0. \<forall>v1::'s0. v_NonessentialFeatureOf v0 v1
      \<longrightarrow> v_PresupposesIndividualSubject v0 v1"
    and h_prior_subject_cannot_be_constituted: "\<forall>v0::'s0. \<forall>v1::'s0.
      v_PresupposesIndividualSubject v0 v1 \<longrightarrow> \<not> v_ConstitutesIndividualSubject v0 v1"
  shows "(v_SpiritualIndividual v_n \<and> v_IndividuatedAt v_n v_w \<and> \<not> v_HasOwnPersonalSubsistenceAt
      v_n v_w) \<and> (\<forall>v0::'s0. v_NonessentialFeatureOf v0 v_n \<longrightarrow> \<not>
      v_ConstitutesIndividualSubject v0 v_n)"
  by (insert assms; rule Substances34.individuality_and_accidents_do_not_supply_personality; assumption)

lemma individuality_and_accidents_do_not_supply_personality_premise_reduction:
  assumes h_assumption_excludes_own_personhood: "\<forall>v0::'s0. \<forall>v1::'s0.
      v_PersonallySustainedByAnotherAt v0 v1 \<longrightarrow> \<not> v_HasOwnPersonalSubsistenceAt v0 v1"
  shows "v_PersonallySustainedByAnotherAt v_n v_w \<longrightarrow> \<not> v_HasOwnPersonalSubsistenceAt v_n
      v_w"
  using assms by blast+

lemma individuality_and_accidents_do_not_supply_personality_with_reduced_premises:
  assumes h_spiritual_nature: "v_SpiritualIndividual v_n"
    and h_individual_identity: "v_IndividuatedAt v_n v_w"
    and h_subsistence_in_another: "v_PersonallySustainedByAnotherAt v_n v_w"
    and h_assumption_excludes_own_personhood: "v_PersonallySustainedByAnotherAt v_n v_w \<longrightarrow> \<not>
      v_HasOwnPersonalSubsistenceAt v_n v_w"
    and h_accident_requires_subject: "\<forall>v0::'s0. \<forall>v1::'s0. v_NonessentialFeatureOf v0 v1
      \<longrightarrow> v_PresupposesIndividualSubject v0 v1"
    and h_prior_subject_cannot_be_constituted: "\<forall>v0::'s0. \<forall>v1::'s0.
      v_PresupposesIndividualSubject v0 v1 \<longrightarrow> \<not> v_ConstitutesIndividualSubject v0 v1"
  shows "(v_SpiritualIndividual v_n \<and> v_IndividuatedAt v_n v_w \<and> \<not> v_HasOwnPersonalSubsistenceAt
      v_n v_w) \<and> (\<forall>v0::'s0. v_NonessentialFeatureOf v0 v_n \<longrightarrow> \<not>
      v_ConstitutesIndividualSubject v0 v_n)"
  using assms by blast

end

text \<open>DM 34.5. The original declaration is @{thm [source] Substances34.partial_subsistence_and_incommunicability}.\<close>
context
  fixes v_IntegralPartOfSubsistence :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_IntegralPartOfNature :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_CompletesTheSubsistenceOf :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_CompleteCreatedSubjecthood :: "'s0 \<Rightarrow> bool"
    and v_InheresInAnotherSubject :: "'s0 \<Rightarrow> bool"
    and v_s :: "'s0"
    and v_m :: "'s0"
    and v_p :: "'s0"
begin

private lemma partial_subsistence_and_incommunicability_canonical_check:
  assumes h_subsistence_follows_physical_parts: "\<forall>v0::'s0. \<forall>v1::'s0. v_IntegralPartOfSubsistence
      v1 v0 \<longrightarrow> (\<exists>v2::'s0. v_IntegralPartOfNature v2 v0 \<and> v_CompletesTheSubsistenceOf
      v1 v2)"
    and h_spirit_lacks_parts: "\<forall>v0::'s0. \<not> v_IntegralPartOfNature v0 v_s"
    and h_material_part: "v_IntegralPartOfNature v_p v_m"
    and h_partial_subsistence: "\<forall>v0::'s0. v_IntegralPartOfNature v0 v_m \<longrightarrow>
      (\<exists>v1::'s0. v_IntegralPartOfSubsistence v1 v_m)"
    and h_complete_subject_independent: "\<forall>v0::'s0. v_CompleteCreatedSubjecthood v0 \<longrightarrow>
      \<not> v_InheresInAnotherSubject v0"
  shows "\<not> (\<exists>v0::'s0. v_IntegralPartOfSubsistence v0 v_s) \<and> (\<exists>v0::'s0.
      v_IntegralPartOfSubsistence v0 v_m) \<and> (v_CompleteCreatedSubjecthood v_m \<longrightarrow> \<not>
      v_InheresInAnotherSubject v_m)"
  by (insert assms; rule Substances34.partial_subsistence_and_incommunicability; assumption)

lemma partial_subsistence_and_incommunicability_premise_reduction:
  assumes h_subsistence_follows_physical_parts: "\<forall>v0::'s0. \<forall>v1::'s0. v_IntegralPartOfSubsistence
      v1 v0 \<longrightarrow> (\<exists>v2::'s0. v_IntegralPartOfNature v2 v0 \<and> v_CompletesTheSubsistenceOf
      v1 v2)"
    and h_partial_subsistence: "\<forall>v0::'s0. v_IntegralPartOfNature v0 v_m \<longrightarrow>
      (\<exists>v1::'s0. v_IntegralPartOfSubsistence v1 v_m)"
    and h_complete_subject_independent: "\<forall>v0::'s0. v_CompleteCreatedSubjecthood v0 \<longrightarrow>
      \<not> v_InheresInAnotherSubject v0"
  shows "\<forall>v0::'s0. v_IntegralPartOfSubsistence v0 v_s \<longrightarrow> (\<exists>v1::'s0.
      v_IntegralPartOfNature v1 v_s \<and> v_CompletesTheSubsistenceOf v0 v1)"
  and "v_IntegralPartOfNature v_p v_m \<longrightarrow> (\<exists>v0::'s0. v_IntegralPartOfSubsistence v0 v_m)"
  and "v_CompleteCreatedSubjecthood v_m \<longrightarrow> \<not> v_InheresInAnotherSubject v_m"
  using assms by blast+

lemma partial_subsistence_and_incommunicability_with_reduced_premises:
  assumes h_subsistence_follows_physical_parts: "\<forall>v0::'s0. v_IntegralPartOfSubsistence v0 v_s
      \<longrightarrow> (\<exists>v1::'s0. v_IntegralPartOfNature v1 v_s \<and> v_CompletesTheSubsistenceOf v0
      v1)"
    and h_spirit_lacks_parts: "\<forall>v0::'s0. \<not> v_IntegralPartOfNature v0 v_s"
    and h_material_part: "v_IntegralPartOfNature v_p v_m"
    and h_partial_subsistence: "v_IntegralPartOfNature v_p v_m \<longrightarrow> (\<exists>v0::'s0.
      v_IntegralPartOfSubsistence v0 v_m)"
    and h_complete_subject_independent: "v_CompleteCreatedSubjecthood v_m \<longrightarrow> \<not>
      v_InheresInAnotherSubject v_m"
  shows "\<not> (\<exists>v0::'s0. v_IntegralPartOfSubsistence v0 v_s) \<and> (\<exists>v0::'s0.
      v_IntegralPartOfSubsistence v0 v_m) \<and> (v_CompleteCreatedSubjecthood v_m \<longrightarrow> \<not>
      v_InheresInAnotherSubject v_m)"
  using assms by blast

lemma partial_subsistence_and_incommunicability_recovers_partial_subsistence:
  assumes h_material_part: "v_IntegralPartOfNature v_p v_m"
    and h_partial_subsistence: "v_IntegralPartOfNature v_p v_m \<longrightarrow> (\<exists>v0::'s0.
      v_IntegralPartOfSubsistence v0 v_m)"
  shows "\<forall>v0::'s0. v_IntegralPartOfNature v0 v_m \<longrightarrow> (\<exists>v1::'s0.
      v_IntegralPartOfSubsistence v1 v_m)"
  using assms by blast

end

text \<open>DM 34.7. The original declaration is @{thm [source] Substances34.the_supposit_acts_through_its_nature}.\<close>
context
  fixes v_ActsThroughNature :: "'s0 \<Rightarrow> 's0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_AttributedTo :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_DirectSourceOfActivity :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_HasPowerToProduceEffects :: "'s0 \<Rightarrow> bool"
    and v_s :: "'s0"
    and v_n :: "'s0"
    and v_m :: "'s0"
    and v_e :: "'s0"
begin

private lemma the_supposit_acts_through_its_nature_canonical_check:
  assumes h_subject_acts_through_nature: "v_ActsThroughNature v_s v_n v_e"
    and h_attribution_and_source: "\<forall>v0::'s0. \<forall>v1::'s0. \<forall>v2::'s0. v_ActsThroughNature v0
      v1 v2 \<longrightarrow> v_AttributedTo v2 v0 \<and> v_DirectSourceOfActivity v1 v2"
    and h_direct_source_requires_power: "\<forall>v0::'s0. v_DirectSourceOfActivity v0 v_e \<longrightarrow>
      v_HasPowerToProduceEffects v0"
    and h_mode_lacks_power: "\<not> v_HasPowerToProduceEffects v_m"
  shows "(v_AttributedTo v_e v_s \<and> v_DirectSourceOfActivity v_n v_e) \<and> \<not> v_DirectSourceOfActivity
      v_m v_e"
  by (insert assms; rule Substances34.the_supposit_acts_through_its_nature; assumption)

lemma the_supposit_acts_through_its_nature_premise_reduction:
  assumes h_attribution_and_source: "\<forall>v0::'s0. \<forall>v1::'s0. \<forall>v2::'s0. v_ActsThroughNature
      v0 v1 v2 \<longrightarrow> v_AttributedTo v2 v0 \<and> v_DirectSourceOfActivity v1 v2"
    and h_direct_source_requires_power: "\<forall>v0::'s0. v_DirectSourceOfActivity v0 v_e \<longrightarrow>
      v_HasPowerToProduceEffects v0"
  shows "v_ActsThroughNature v_s v_n v_e \<longrightarrow> v_AttributedTo v_e v_s \<and>
      v_DirectSourceOfActivity v_n v_e"
  and "v_DirectSourceOfActivity v_m v_e \<longrightarrow> v_HasPowerToProduceEffects v_m"
  using assms by blast+

lemma the_supposit_acts_through_its_nature_with_reduced_premises:
  assumes h_subject_acts_through_nature: "v_ActsThroughNature v_s v_n v_e"
    and h_attribution_and_source: "v_ActsThroughNature v_s v_n v_e \<longrightarrow> v_AttributedTo v_e v_s
      \<and> v_DirectSourceOfActivity v_n v_e"
    and h_direct_source_requires_power: "v_DirectSourceOfActivity v_m v_e \<longrightarrow>
      v_HasPowerToProduceEffects v_m"
    and h_mode_lacks_power: "\<not> v_HasPowerToProduceEffects v_m"
  shows "(v_AttributedTo v_e v_s \<and> v_DirectSourceOfActivity v_n v_e) \<and> \<not> v_DirectSourceOfActivity
      v_m v_e"
  using assms by blast

end

text \<open>DM 34.8. The original declaration is @{thm [source] Substances34.concrete_and_abstract_in_second_substances}.\<close>
context
  fixes v_AppliesToConcreteIndividual :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_SignifiesAnUnspecifiedIndividual :: "'s0 \<Rightarrow> bool"
    and v_DesignatesOnlyTheNature :: "'s0 \<Rightarrow> bool"
    and v_ClassifiesWholeSubstances :: "'s0 \<Rightarrow> bool"
    and v_c :: "'s0"
    and v_a :: "'s0"
    and v_p :: "'s0"
begin

private lemma concrete_and_abstract_in_second_substances_canonical_check:
  assumes h_concrete_predication: "v_AppliesToConcreteIndividual v_c v_p"
    and h_concrete_term_includes_subject: "\<forall>v0::'s0. \<forall>v1::'s0. v_AppliesToConcreteIndividual v0
      v1 \<longrightarrow> v_SignifiesAnUnspecifiedIndividual v0"
    and h_abstract_term: "v_DesignatesOnlyTheNature v_a"
    and h_abstraction_excludes_subject: "\<forall>v0::'s0. v_DesignatesOnlyTheNature v0 \<longrightarrow> \<not>
      v_SignifiesAnUnspecifiedIndividual v0"
    and h_classification_of_concrete_term: "\<forall>v0::'s0. \<forall>v1::'s0. v_AppliesToConcreteIndividual v0
      v1 \<longrightarrow> v_ClassifiesWholeSubstances v0"
  shows "\<not> v_c = v_a \<and> v_ClassifiesWholeSubstances v_c"
  by (insert assms; rule Substances34.concrete_and_abstract_in_second_substances; assumption)

lemma concrete_and_abstract_in_second_substances_premise_reduction:
  assumes h_concrete_term_includes_subject: "\<forall>v0::'s0. \<forall>v1::'s0. v_AppliesToConcreteIndividual
      v0 v1 \<longrightarrow> v_SignifiesAnUnspecifiedIndividual v0"
    and h_abstraction_excludes_subject: "\<forall>v0::'s0. v_DesignatesOnlyTheNature v0 \<longrightarrow> \<not>
      v_SignifiesAnUnspecifiedIndividual v0"
    and h_classification_of_concrete_term: "\<forall>v0::'s0. \<forall>v1::'s0. v_AppliesToConcreteIndividual v0
      v1 \<longrightarrow> v_ClassifiesWholeSubstances v0"
  shows "v_AppliesToConcreteIndividual v_c v_p \<longrightarrow> v_SignifiesAnUnspecifiedIndividual v_c"
  and "v_DesignatesOnlyTheNature v_a \<longrightarrow> \<not> v_SignifiesAnUnspecifiedIndividual v_a"
  and "v_AppliesToConcreteIndividual v_c v_p \<longrightarrow> v_ClassifiesWholeSubstances v_c"
  using assms by blast+

lemma concrete_and_abstract_in_second_substances_with_reduced_premises:
  assumes h_concrete_predication: "v_AppliesToConcreteIndividual v_c v_p"
    and h_concrete_term_includes_subject: "v_AppliesToConcreteIndividual v_c v_p \<longrightarrow>
      v_SignifiesAnUnspecifiedIndividual v_c"
    and h_abstract_term: "v_DesignatesOnlyTheNature v_a"
    and h_abstraction_excludes_subject: "v_DesignatesOnlyTheNature v_a \<longrightarrow> \<not>
      v_SignifiesAnUnspecifiedIndividual v_a"
    and h_classification_of_concrete_term: "v_AppliesToConcreteIndividual v_c v_p \<longrightarrow>
      v_ClassifiesWholeSubstances v_c"
  shows "\<not> v_c = v_a \<and> v_ClassifiesWholeSubstances v_c"
  using assms by metis

end

text \<open>DM 35.1. The original declaration is @{thm [source] Substances35.possible_and_actual_separate_intelligences}.\<close>
context
  fixes v_CoherentKindOfCreature :: "'s0 \<Rightarrow> bool"
    and v_CreatableKind :: "'s0 \<Rightarrow> bool"
    and v_PerfectCreatedOrder :: "'s0 \<Rightarrow> bool"
    and v_RequiresInstancesOfKind :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_RealizesIn :: "'s0 \<Rightarrow> 's0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_k :: "'s0"
    and v_u :: "'s0"
begin

private lemma possible_and_actual_separate_intelligences_canonical_check:
  assumes h_kind_coherent: "v_CoherentKindOfCreature v_k"
    and h_coherent_kinds_creatable: "\<forall>v0::'s0. v_CoherentKindOfCreature v0 \<longrightarrow>
      v_CreatableKind v0"
    and h_complete_order: "v_PerfectCreatedOrder v_u"
    and h_completeness_requires_kind: "\<forall>v0::'s0. v_PerfectCreatedOrder v0 \<longrightarrow>
      v_RequiresInstancesOfKind v0 v_k"
    and h_required_kinds_instantiated: "\<forall>v0::'s0. \<forall>v1::'s0. v_RequiresInstancesOfKind v0 v1
      \<longrightarrow> (\<exists>v2::'s0. v_RealizesIn v2 v1 v0)"
  shows "v_CreatableKind v_k \<and> (\<exists>v0::'s0. v_RealizesIn v0 v_k v_u)"
  by (insert assms; rule Substances35.possible_and_actual_separate_intelligences; assumption)

lemma possible_and_actual_separate_intelligences_premise_reduction:
  assumes h_coherent_kinds_creatable: "\<forall>v0::'s0. v_CoherentKindOfCreature v0 \<longrightarrow>
      v_CreatableKind v0"
    and h_completeness_requires_kind: "\<forall>v0::'s0. v_PerfectCreatedOrder v0 \<longrightarrow>
      v_RequiresInstancesOfKind v0 v_k"
    and h_required_kinds_instantiated: "\<forall>v0::'s0. \<forall>v1::'s0. v_RequiresInstancesOfKind v0 v1
      \<longrightarrow> (\<exists>v2::'s0. v_RealizesIn v2 v1 v0)"
  shows "v_CoherentKindOfCreature v_k \<longrightarrow> v_CreatableKind v_k"
  and "v_PerfectCreatedOrder v_u \<longrightarrow> v_RequiresInstancesOfKind v_u v_k"
  and "v_RequiresInstancesOfKind v_u v_k \<longrightarrow> (\<exists>v0::'s0. v_RealizesIn v0 v_k v_u)"
  using assms by blast+

lemma possible_and_actual_separate_intelligences_with_reduced_premises:
  assumes h_kind_coherent: "v_CoherentKindOfCreature v_k"
    and h_coherent_kinds_creatable: "v_CoherentKindOfCreature v_k \<longrightarrow> v_CreatableKind v_k"
    and h_complete_order: "v_PerfectCreatedOrder v_u"
    and h_completeness_requires_kind: "v_PerfectCreatedOrder v_u \<longrightarrow> v_RequiresInstancesOfKind v_u
      v_k"
    and h_required_kinds_instantiated: "v_RequiresInstancesOfKind v_u v_k \<longrightarrow> (\<exists>v0::'s0.
      v_RealizesIn v0 v_k v_u)"
  shows "v_CreatableKind v_k \<and> (\<exists>v0::'s0. v_RealizesIn v0 v_k v_u)"
  using assms by blast

end

text \<open>DM 35.2. The original declaration is @{thm [source] Substances35.knowledge_in_the_embodied_state}.\<close>
context
  fixes v_NaturallyGraspsEssenceWhileEmbodied :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_AdequateLikenessOf :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_UnderCommonConcept :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_HasNonspecificKnowledgeOf :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_SensibleRepresentation :: "'s0 \<Rightarrow> bool"
    and v_i :: "'s0"
    and v_a :: "'s0"
begin

private lemma knowledge_in_the_embodied_state_canonical_check:
  assumes h_adequate_representation_required: "v_NaturallyGraspsEssenceWhileEmbodied v_i v_a \<longrightarrow>
      (\<exists>v0::'s0. v_SensibleRepresentation v0 \<and> v_AdequateLikenessOf v0 v_a)"
    and h_senses_cannot_supply_it: "\<forall>v0::'s0. v_SensibleRepresentation v0 \<longrightarrow> \<not>
      v_AdequateLikenessOf v0 v_a"
    and h_common_description: "v_UnderCommonConcept v_i v_a"
    and h_common_description_conveys_knowledge: "\<forall>v0::'s0. \<forall>v1::'s0. v_UnderCommonConcept v0 v1
      \<longrightarrow> v_HasNonspecificKnowledgeOf v0 v1"
  shows "\<not> v_NaturallyGraspsEssenceWhileEmbodied v_i v_a \<and> v_HasNonspecificKnowledgeOf v_i v_a"
  by (insert assms; rule Substances35.knowledge_in_the_embodied_state; assumption)

lemma knowledge_in_the_embodied_state_premise_reduction:
  assumes h_common_description_conveys_knowledge: "\<forall>v0::'s0. \<forall>v1::'s0. v_UnderCommonConcept v0
      v1 \<longrightarrow> v_HasNonspecificKnowledgeOf v0 v1"
  shows "v_UnderCommonConcept v_i v_a \<longrightarrow> v_HasNonspecificKnowledgeOf v_i v_a"
  using assms by blast+

lemma knowledge_in_the_embodied_state_with_reduced_premises:
  assumes h_adequate_representation_required: "v_NaturallyGraspsEssenceWhileEmbodied v_i v_a \<longrightarrow>
      (\<exists>v0::'s0. v_SensibleRepresentation v0 \<and> v_AdequateLikenessOf v0 v_a)"
    and h_senses_cannot_supply_it: "\<forall>v0::'s0. v_SensibleRepresentation v0 \<longrightarrow> \<not>
      v_AdequateLikenessOf v0 v_a"
    and h_common_description: "v_UnderCommonConcept v_i v_a"
    and h_common_description_conveys_knowledge: "v_UnderCommonConcept v_i v_a \<longrightarrow>
      v_HasNonspecificKnowledgeOf v_i v_a"
  shows "\<not> v_NaturallyGraspsEssenceWhileEmbodied v_i v_a \<and> v_HasNonspecificKnowledgeOf v_i v_a"
  using assms by blast

end

text \<open>DM 35.5. The original declaration is @{thm [source] Substances35.free_spiritual_appetite}.\<close>
context
  fixes v_IntellectualJudgment :: "'s0 \<Rightarrow> bool"
    and v_CapacityForFreeChoice :: "'s0 \<Rightarrow> bool"
    and v_MorallyDefective :: "'s0 \<Rightarrow> bool"
    and v_ClearlySeesSupremeGood :: "'s0 \<Rightarrow> bool"
    and v_AppearsGoodTo :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_CanChoose :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_NecessarilyLovesAboveAll :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_a :: "'s0"
    and v_g :: "'s0"
    and v_x :: "'s0"
begin

private lemma free_spiritual_appetite_canonical_check:
  assumes h_intellectual_judgment: "v_IntellectualJudgment v_a"
    and h_judgment_permits_choice: "\<forall>v0::'s0. v_IntellectualJudgment v0 \<longrightarrow>
      v_CapacityForFreeChoice v0"
    and h_appears_good: "v_AppearsGoodTo v_x v_a"
    and h_available_choice: "\<forall>v0::'s0. \<forall>v1::'s0. v_CapacityForFreeChoice v0 \<longrightarrow>
      v_AppearsGoodTo v1 v0 \<longrightarrow> v_CanChoose v0 v1"
    and h_defective_option: "v_MorallyDefective v_x"
    and h_necessary_love_requires_vision: "v_NecessarilyLovesAboveAll v_a v_g \<longrightarrow>
      v_ClearlySeesSupremeGood v_a"
    and h_vision_absent: "\<not> v_ClearlySeesSupremeGood v_a"
  shows "v_CapacityForFreeChoice v_a \<and> (\<exists>v0::'s0. v_CanChoose v_a v0 \<and> v_MorallyDefective v0)
      \<and> \<not> v_NecessarilyLovesAboveAll v_a v_g"
  by (insert assms; rule Substances35.free_spiritual_appetite; assumption)

lemma free_spiritual_appetite_premise_reduction:
  assumes h_judgment_permits_choice: "\<forall>v0::'s0. v_IntellectualJudgment v0 \<longrightarrow>
      v_CapacityForFreeChoice v0"
    and h_available_choice: "\<forall>v0::'s0. \<forall>v1::'s0. v_CapacityForFreeChoice v0 \<longrightarrow>
      v_AppearsGoodTo v1 v0 \<longrightarrow> v_CanChoose v0 v1"
  shows "v_IntellectualJudgment v_a \<longrightarrow> v_CapacityForFreeChoice v_a"
  and "v_CapacityForFreeChoice v_a \<longrightarrow> v_AppearsGoodTo v_x v_a \<longrightarrow> v_CanChoose v_a
      v_x"
  using assms by blast+

lemma free_spiritual_appetite_with_reduced_premises:
  assumes h_intellectual_judgment: "v_IntellectualJudgment v_a"
    and h_judgment_permits_choice: "v_IntellectualJudgment v_a \<longrightarrow> v_CapacityForFreeChoice v_a"
    and h_appears_good: "v_AppearsGoodTo v_x v_a"
    and h_available_choice: "v_CapacityForFreeChoice v_a \<longrightarrow> v_AppearsGoodTo v_x v_a
      \<longrightarrow> v_CanChoose v_a v_x"
    and h_defective_option: "v_MorallyDefective v_x"
    and h_necessary_love_requires_vision: "v_NecessarilyLovesAboveAll v_a v_g \<longrightarrow>
      v_ClearlySeesSupremeGood v_a"
    and h_vision_absent: "\<not> v_ClearlySeesSupremeGood v_a"
  shows "v_CapacityForFreeChoice v_a \<and> (\<exists>v0::'s0. v_CanChoose v_a v0 \<and> v_MorallyDefective v0)
      \<and> \<not> v_NecessarilyLovesAboveAll v_a v_g"
  using assms by blast

end

text \<open>DM 35.6. The original declaration is @{thm [source] Substances35.transitive_power_of_created_intelligences}.\<close>
context
  fixes v_DirectlyBringsSubstanceIntoExistence :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_Creates :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_ProducesSubstantialFormFromMatter :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_HasPowerToMove :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_CanChangeLocationOf :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_a :: "'s0"
    and v_b :: "'s0"
begin

private lemma transitive_power_of_created_intelligences_canonical_check:
  assumes h_routes_of_direct_production: "v_DirectlyBringsSubstanceIntoExistence v_a v_b \<longrightarrow>
      v_Creates v_a v_b \<or> v_ProducesSubstantialFormFromMatter v_a v_b"
    and h_no_creation: "\<not> v_Creates v_a v_b"
    and h_no_immediate_generation: "\<not> v_ProducesSubstantialFormFromMatter v_a v_b"
    and h_power_of_motion: "v_HasPowerToMove v_a v_b"
    and h_movement_within_power: "\<forall>v0::'s0. \<forall>v1::'s0. v_HasPowerToMove v0 v1 \<longrightarrow>
      v_CanChangeLocationOf v0 v1"
  shows "\<not> v_DirectlyBringsSubstanceIntoExistence v_a v_b \<and> v_CanChangeLocationOf v_a v_b"
  by (insert assms; rule Substances35.transitive_power_of_created_intelligences; assumption)

lemma transitive_power_of_created_intelligences_premise_reduction:
  assumes h_movement_within_power: "\<forall>v0::'s0. \<forall>v1::'s0. v_HasPowerToMove v0 v1 \<longrightarrow>
      v_CanChangeLocationOf v0 v1"
  shows "v_HasPowerToMove v_a v_b \<longrightarrow> v_CanChangeLocationOf v_a v_b"
  using assms by blast+

lemma transitive_power_of_created_intelligences_with_reduced_premises:
  assumes h_routes_of_direct_production: "v_DirectlyBringsSubstanceIntoExistence v_a v_b \<longrightarrow>
      v_Creates v_a v_b \<or> v_ProducesSubstantialFormFromMatter v_a v_b"
    and h_no_creation: "\<not> v_Creates v_a v_b"
    and h_no_immediate_generation: "\<not> v_ProducesSubstantialFormFromMatter v_a v_b"
    and h_power_of_motion: "v_HasPowerToMove v_a v_b"
    and h_movement_within_power: "v_HasPowerToMove v_a v_b \<longrightarrow> v_CanChangeLocationOf v_a v_b"
  shows "\<not> v_DirectlyBringsSubstanceIntoExistence v_a v_b \<and> v_CanChangeLocationOf v_a v_b"
  using assms by blast

end

text \<open>DM 36.2. The original declaration is @{thm [source] Substances36.matter_belongs_to_the_essential_whole}.\<close>
context
  fixes v_MatterOf :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_FormOf :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_IntrinsicPrinciple :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_EssentialPart :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_m :: "'s0"
    and v_f :: "'s0"
    and v_x :: "'s0"
begin

private lemma matter_belongs_to_the_essential_whole_canonical_check:
  assumes h_material_part: "v_MatterOf v_m v_x"
    and h_formal_part: "v_FormOf v_f v_x"
    and h_distinct_principles: "\<not> v_m = v_f"
    and h_matter_is_intrinsic: "\<forall>v0::'s0. v_MatterOf v0 v_x \<longrightarrow> v_IntrinsicPrinciple v0
      v_x"
    and h_form_is_intrinsic: "\<forall>v0::'s0. v_FormOf v0 v_x \<longrightarrow> v_IntrinsicPrinciple v0 v_x"
    and h_intrinsic_parts_essential: "\<forall>v0::'s0. v_IntrinsicPrinciple v0 v_x \<longrightarrow>
      v_EssentialPart v0 v_x"
  shows "v_EssentialPart v_m v_x \<and> v_EssentialPart v_f v_x \<and> \<not> (\<forall>v0::'s0. v_EssentialPart
      v0 v_x \<longrightarrow> v0 = v_f)"
  by (insert assms; rule Substances36.matter_belongs_to_the_essential_whole; assumption)

lemma matter_belongs_to_the_essential_whole_premise_reduction:
  assumes h_matter_is_intrinsic: "\<forall>v0::'s0. v_MatterOf v0 v_x \<longrightarrow> v_IntrinsicPrinciple v0
      v_x"
    and h_form_is_intrinsic: "\<forall>v0::'s0. v_FormOf v0 v_x \<longrightarrow> v_IntrinsicPrinciple v0 v_x"
    and h_intrinsic_parts_essential: "\<forall>v0::'s0. v_IntrinsicPrinciple v0 v_x \<longrightarrow>
      v_EssentialPart v0 v_x"
  shows "v_MatterOf v_m v_x \<longrightarrow> v_IntrinsicPrinciple v_m v_x"
  and "v_FormOf v_f v_x \<longrightarrow> v_IntrinsicPrinciple v_f v_x"
  and "(v_IntrinsicPrinciple v_m v_x \<longrightarrow> v_EssentialPart v_m v_x) \<and> (v_IntrinsicPrinciple v_f
      v_x \<longrightarrow> v_EssentialPart v_f v_x)"
  using assms by blast+

lemma matter_belongs_to_the_essential_whole_with_reduced_premises:
  assumes h_material_part: "v_MatterOf v_m v_x"
    and h_formal_part: "v_FormOf v_f v_x"
    and h_distinct_principles: "\<not> v_m = v_f"
    and h_matter_is_intrinsic: "v_MatterOf v_m v_x \<longrightarrow> v_IntrinsicPrinciple v_m v_x"
    and h_form_is_intrinsic: "v_FormOf v_f v_x \<longrightarrow> v_IntrinsicPrinciple v_f v_x"
    and h_intrinsic_parts_essential: "(v_IntrinsicPrinciple v_m v_x \<longrightarrow> v_EssentialPart v_m v_x)
      \<and> (v_IntrinsicPrinciple v_f v_x \<longrightarrow> v_EssentialPart v_f v_x)"
  shows "v_EssentialPart v_m v_x \<and> v_EssentialPart v_f v_x \<and> \<not> (\<forall>v0::'s0. v_EssentialPart
      v0 v_x \<longrightarrow> v0 = v_f)"
  using assms by metis

end

text \<open>DM 37.1. The original declaration is @{thm [source] Substances37.physical_and_predicamental_accident}.\<close>
context
  fixes v_PhysicalAccident :: "'s0 \<Rightarrow> bool"
    and v_IntrinsicNonessentialDetermination :: "'s0 \<Rightarrow> bool"
    and v_AccidentalCategoryMember :: "'s0 \<Rightarrow> bool"
    and v_q :: "'s0"
begin

private lemma physical_and_predicamental_accident_canonical_check:
  assumes h_intrinsic_criterion: "\<forall>v0::'s0. v_PhysicalAccident v0 \<longleftrightarrow>
      v_IntrinsicNonessentialDetermination v0"
    and h_category_membership: "v_AccidentalCategoryMember v_q"
    and h_intrinsic_change_absent: "\<not> v_IntrinsicNonessentialDetermination v_q"
  shows "(\<forall>v0::'s0. v_PhysicalAccident v0 \<longrightarrow> v_IntrinsicNonessentialDetermination v0)
      \<and> \<not> (\<forall>v0::'s0. v_AccidentalCategoryMember v0 \<longrightarrow> v_PhysicalAccident v0)"
  by (insert assms; rule Substances37.physical_and_predicamental_accident; assumption)

lemma physical_and_predicamental_accident_premise_reduction:
  assumes h_intrinsic_criterion: "\<forall>v0::'s0. v_PhysicalAccident v0 \<longleftrightarrow>
      v_IntrinsicNonessentialDetermination v0"
  shows "\<forall>v0::'s0. v_PhysicalAccident v0 \<longrightarrow> v_IntrinsicNonessentialDetermination v0"
  using assms by blast+

lemma physical_and_predicamental_accident_with_reduced_premises:
  assumes h_intrinsic_criterion: "\<forall>v0::'s0. v_PhysicalAccident v0 \<longrightarrow>
      v_IntrinsicNonessentialDetermination v0"
    and h_category_membership: "v_AccidentalCategoryMember v_q"
    and h_intrinsic_change_absent: "\<not> v_IntrinsicNonessentialDetermination v_q"
  shows "(\<forall>v0::'s0. v_PhysicalAccident v0 \<longrightarrow> v_IntrinsicNonessentialDetermination v0)
      \<and> \<not> (\<forall>v0::'s0. v_AccidentalCategoryMember v0 \<longrightarrow> v_PhysicalAccident v0)"
  using assms by blast

end

text \<open>DM 37.2. The original declaration is @{thm [source] Substances37.actual_and_aptitudinal_inherence}.\<close>
context
  fixes v_AccidentExistingApartFrom :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_SuitedToInhereIn :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_ActuallyInheres :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_ModalAccident :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_ActuallyJoinedToBearer :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_CharacterizesOnlyExternally :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_e :: "'s0"
    and v_m :: "'s0"
    and v_s :: "'s0"
    and v_d :: "'s0"
begin

private lemma actual_and_aptitudinal_inherence_canonical_check:
  assumes h_separation: "v_AccidentExistingApartFrom v_e v_s"
    and h_aptitude_persists: "\<forall>v0::'s0. \<forall>v1::'s0. v_AccidentExistingApartFrom v0 v1
      \<longrightarrow> v_SuitedToInhereIn v0 v1 \<and> \<not> v_ActuallyInheres v0 v1"
    and h_dependent_mode: "v_ModalAccident v_m v_s"
    and h_mode_requires_bearer: "\<forall>v0::'s0. \<forall>v1::'s0. v_ModalAccident v0 v1 \<longrightarrow>
      v_ActuallyJoinedToBearer v0 v1"
    and h_external_description: "v_CharacterizesOnlyExternally v_d v_s"
    and h_no_inherence_required: "\<forall>v0::'s0. \<forall>v1::'s0. v_CharacterizesOnlyExternally v0 v1
      \<longrightarrow> \<not> v_ActuallyInheres v0 v1"
  shows "(v_SuitedToInhereIn v_e v_s \<and> \<not> v_ActuallyInheres v_e v_s) \<and> v_ActuallyJoinedToBearer
      v_m v_s \<and> \<not> v_ActuallyInheres v_d v_s"
  by (insert assms; rule Substances37.actual_and_aptitudinal_inherence; assumption)

lemma actual_and_aptitudinal_inherence_premise_reduction:
  assumes h_aptitude_persists: "\<forall>v0::'s0. \<forall>v1::'s0. v_AccidentExistingApartFrom v0 v1
      \<longrightarrow> v_SuitedToInhereIn v0 v1 \<and> \<not> v_ActuallyInheres v0 v1"
    and h_mode_requires_bearer: "\<forall>v0::'s0. \<forall>v1::'s0. v_ModalAccident v0 v1 \<longrightarrow>
      v_ActuallyJoinedToBearer v0 v1"
    and h_no_inherence_required: "\<forall>v0::'s0. \<forall>v1::'s0. v_CharacterizesOnlyExternally v0 v1
      \<longrightarrow> \<not> v_ActuallyInheres v0 v1"
  shows "v_AccidentExistingApartFrom v_e v_s \<longrightarrow> v_SuitedToInhereIn v_e v_s \<and> \<not>
      v_ActuallyInheres v_e v_s"
  and "v_ModalAccident v_m v_s \<longrightarrow> v_ActuallyJoinedToBearer v_m v_s"
  and "v_CharacterizesOnlyExternally v_d v_s \<longrightarrow> \<not> v_ActuallyInheres v_d v_s"
  using assms by blast+

lemma actual_and_aptitudinal_inherence_with_reduced_premises:
  assumes h_separation: "v_AccidentExistingApartFrom v_e v_s"
    and h_aptitude_persists: "v_AccidentExistingApartFrom v_e v_s \<longrightarrow> v_SuitedToInhereIn v_e v_s
      \<and> \<not> v_ActuallyInheres v_e v_s"
    and h_dependent_mode: "v_ModalAccident v_m v_s"
    and h_mode_requires_bearer: "v_ModalAccident v_m v_s \<longrightarrow> v_ActuallyJoinedToBearer v_m v_s"
    and h_external_description: "v_CharacterizesOnlyExternally v_d v_s"
    and h_no_inherence_required: "v_CharacterizesOnlyExternally v_d v_s \<longrightarrow> \<not>
      v_ActuallyInheres v_d v_s"
  shows "(v_SuitedToInhereIn v_e v_s \<and> \<not> v_ActuallyInheres v_e v_s) \<and> v_ActuallyJoinedToBearer
      v_m v_s \<and> \<not> v_ActuallyInheres v_d v_s"
  using assms by blast

end

text \<open>DM 38.1. The original declaration is @{thm [source] Substances38.possible_priority_and_coeval_accidents}.\<close>
context
  fixes v_PresentAt :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_Earlier :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_s :: "'s0"
    and v_a :: "'s0"
    and v_b :: "'s0"
    and v_t :: "'s0"
    and v_u :: "'s0"
begin

private lemma possible_priority_and_coeval_accidents_canonical_check:
  assumes h_subject_present: "v_PresentAt v_s v_t"
    and h_feature_initially_absent: "\<not> v_PresentAt v_a v_t"
    and h_feature_later_present: "v_PresentAt v_a v_u"
    and h_time_order: "v_Earlier v_t v_u"
    and h_accompanying_feature: "\<forall>v0::'s0. v_PresentAt v_s v0 \<longleftrightarrow> v_PresentAt v_b v0"
  shows "(\<exists>v0::'s0. \<exists>v1::'s0. v_Earlier v0 v1 \<and> v_PresentAt v_s v0 \<and> \<not>
      v_PresentAt v_a v0 \<and> v_PresentAt v_a v1) \<and> \<not> (\<exists>v0::'s0. v_PresentAt v_s v0 \<and>
      \<not> v_PresentAt v_b v0)"
  by (insert assms; rule Substances38.possible_priority_and_coeval_accidents; assumption)

lemma possible_priority_and_coeval_accidents_premise_reduction:
  assumes h_accompanying_feature: "\<forall>v0::'s0. v_PresentAt v_s v0 \<longleftrightarrow> v_PresentAt v_b
      v0"
  shows "\<forall>v0::'s0. v_PresentAt v_s v0 \<longrightarrow> v_PresentAt v_b v0"
  using assms by blast+

lemma possible_priority_and_coeval_accidents_with_reduced_premises:
  assumes h_subject_present: "v_PresentAt v_s v_t"
    and h_feature_initially_absent: "\<not> v_PresentAt v_a v_t"
    and h_feature_later_present: "v_PresentAt v_a v_u"
    and h_time_order: "v_Earlier v_t v_u"
    and h_accompanying_feature: "\<forall>v0::'s0. v_PresentAt v_s v0 \<longrightarrow> v_PresentAt v_b v0"
  shows "(\<exists>v0::'s0. \<exists>v1::'s0. v_Earlier v0 v1 \<and> v_PresentAt v_s v0 \<and> \<not>
      v_PresentAt v_a v0 \<and> v_PresentAt v_a v1) \<and> \<not> (\<exists>v0::'s0. v_PresentAt v_s v0 \<and>
      \<not> v_PresentAt v_b v0)"
  using assms by blast

end

text \<open>DM 38.2. The original declaration is @{thm [source] Substances38.orders_of_knowing_substance_and_accident}.\<close>
context
  fixes v_FullyKnowsAsAccidentAt :: "'s0 \<Rightarrow> 's0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_UnderstandsSubstrateAt :: "'s0 \<Rightarrow> 's0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_PerceivesConcreteFeatureAt :: "'s0 \<Rightarrow> 's0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_ApprehendsAt :: "'s0 \<Rightarrow> 's0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_i :: "'s0"
    and v_a :: "'s0"
    and v_s :: "'s0"
    and v_t :: "'s0"
begin

private lemma orders_of_knowing_substance_and_accident_canonical_check:
  assumes h_full_knowledge_requires_bearer: "\<forall>v0::'s0. v_FullyKnowsAsAccidentAt v_i v_a v0
      \<longrightarrow> v_UnderstandsSubstrateAt v_i v_s v0"
    and h_perceives_feature: "v_PerceivesConcreteFeatureAt v_i v_a v_t"
    and h_bearer_not_yet_understood: "\<not> v_UnderstandsSubstrateAt v_i v_s v_t"
    and h_perception_enables_recognition: "\<forall>v0::'s0. v_PerceivesConcreteFeatureAt v_i v_a v0
      \<longrightarrow> v_ApprehendsAt v_i v_a v0"
  shows "v_ApprehendsAt v_i v_a v_t \<and> \<not> v_FullyKnowsAsAccidentAt v_i v_a v_t"
  by (insert assms; rule Substances38.orders_of_knowing_substance_and_accident; assumption)

lemma orders_of_knowing_substance_and_accident_premise_reduction:
  assumes h_full_knowledge_requires_bearer: "\<forall>v0::'s0. v_FullyKnowsAsAccidentAt v_i v_a v0
      \<longrightarrow> v_UnderstandsSubstrateAt v_i v_s v0"
    and h_perception_enables_recognition: "\<forall>v0::'s0. v_PerceivesConcreteFeatureAt v_i v_a v0
      \<longrightarrow> v_ApprehendsAt v_i v_a v0"
  shows "v_FullyKnowsAsAccidentAt v_i v_a v_t \<longrightarrow> v_UnderstandsSubstrateAt v_i v_s v_t"
  and "v_PerceivesConcreteFeatureAt v_i v_a v_t \<longrightarrow> v_ApprehendsAt v_i v_a v_t"
  using assms by blast+

lemma orders_of_knowing_substance_and_accident_with_reduced_premises:
  assumes h_full_knowledge_requires_bearer: "v_FullyKnowsAsAccidentAt v_i v_a v_t \<longrightarrow>
      v_UnderstandsSubstrateAt v_i v_s v_t"
    and h_perceives_feature: "v_PerceivesConcreteFeatureAt v_i v_a v_t"
    and h_bearer_not_yet_understood: "\<not> v_UnderstandsSubstrateAt v_i v_s v_t"
    and h_perception_enables_recognition: "v_PerceivesConcreteFeatureAt v_i v_a v_t \<longrightarrow>
      v_ApprehendsAt v_i v_a v_t"
  shows "v_ApprehendsAt v_i v_a v_t \<and> \<not> v_FullyKnowsAsAccidentAt v_i v_a v_t"
  using assms by blast

end

text \<open>DM 39.2. The original declaration is @{thm [source] Substances39.inductive_sufficiency_of_the_nine_genera}.\<close>
context
  fixes v_CategoricalAccident :: "'s0 \<Rightarrow> bool"
    and v_IntrinsicForm :: "'s0 \<Rightarrow> bool"
    and v_ExternallyGroundedDescription :: "'s0 \<Rightarrow> bool"
    and v_Quantity :: "'s0 \<Rightarrow> bool"
    and v_Quality :: "'s0 \<Rightarrow> bool"
    and v_Relation :: "'s0 \<Rightarrow> bool"
    and v_FallsUnderRemainingSixCategories :: "'s0 \<Rightarrow> bool"
    and v_Acts :: "'s0 \<Rightarrow> bool"
    and v_Undergoes :: "'s0 \<Rightarrow> bool"
    and v_Where :: "'s0 \<Rightarrow> bool"
    and v_When :: "'s0 \<Rightarrow> bool"
    and v_Position :: "'s0 \<Rightarrow> bool"
    and v_WearingOrEquipment :: "'s0 \<Rightarrow> bool"
begin

private lemma inductive_sufficiency_of_the_nine_genera_canonical_check:
  assumes h_initial_survey: "\<forall>v0::'s0. v_CategoricalAccident v0 \<longrightarrow> v_IntrinsicForm v0
      \<or> v_ExternallyGroundedDescription v0"
    and h_intrinsic_inventory: "\<forall>v0::'s0. v_IntrinsicForm v0 \<longrightarrow> v_Quantity v0 \<or>
      v_Quality v0 \<or> v_Relation v0 \<or> v_FallsUnderRemainingSixCategories v0"
    and h_external_inventory: "\<forall>v0::'s0. v_CategoricalAccident v0 \<longrightarrow>
      v_ExternallyGroundedDescription v0 \<longrightarrow> v_Quantity v0 \<or> v_Quality v0 \<or> v_Relation v0
      \<or> v_FallsUnderRemainingSixCategories v0"
    and h_remaining_six: "\<forall>v0::'s0. v_FallsUnderRemainingSixCategories v0 \<longleftrightarrow> v_Acts
      v0 \<or> v_Undergoes v0 \<or> v_Where v0 \<or> v_When v0 \<or> v_Position v0 \<or> v_WearingOrEquipment
      v0"
  shows "\<forall>topic0::'s0. v_CategoricalAccident topic0 \<longrightarrow> v_Quantity topic0 \<or> v_Quality
      topic0 \<or> v_Relation topic0 \<or> v_Acts topic0 \<or> v_Undergoes topic0 \<or> v_Where topic0 \<or>
      v_When topic0 \<or> v_Position topic0 \<or> v_WearingOrEquipment topic0"
  by (insert assms; rule Substances39.inductive_sufficiency_of_the_nine_genera; assumption)

lemma inductive_sufficiency_of_the_nine_genera_premise_reduction:
  assumes h_remaining_six: "\<forall>v0::'s0. v_FallsUnderRemainingSixCategories v0 \<longleftrightarrow> v_Acts
      v0 \<or> v_Undergoes v0 \<or> v_Where v0 \<or> v_When v0 \<or> v_Position v0 \<or> v_WearingOrEquipment
      v0"
  shows "\<forall>v0::'s0. v_FallsUnderRemainingSixCategories v0 \<longrightarrow> v_Acts v0 \<or> v_Undergoes
      v0 \<or> v_Where v0 \<or> v_When v0 \<or> v_Position v0 \<or> v_WearingOrEquipment v0"
  using assms by blast+

lemma inductive_sufficiency_of_the_nine_genera_with_reduced_premises:
  assumes h_initial_survey: "\<forall>v0::'s0. v_CategoricalAccident v0 \<longrightarrow> v_IntrinsicForm v0
      \<or> v_ExternallyGroundedDescription v0"
    and h_intrinsic_inventory: "\<forall>v0::'s0. v_IntrinsicForm v0 \<longrightarrow> v_Quantity v0 \<or>
      v_Quality v0 \<or> v_Relation v0 \<or> v_FallsUnderRemainingSixCategories v0"
    and h_external_inventory: "\<forall>v0::'s0. v_CategoricalAccident v0 \<longrightarrow>
      v_ExternallyGroundedDescription v0 \<longrightarrow> v_Quantity v0 \<or> v_Quality v0 \<or> v_Relation v0
      \<or> v_FallsUnderRemainingSixCategories v0"
    and h_remaining_six: "\<forall>v0::'s0. v_FallsUnderRemainingSixCategories v0 \<longrightarrow> v_Acts v0
      \<or> v_Undergoes v0 \<or> v_Where v0 \<or> v_When v0 \<or> v_Position v0 \<or> v_WearingOrEquipment v0"
  shows "\<forall>topic0::'s0. v_CategoricalAccident topic0 \<longrightarrow> v_Quantity topic0 \<or> v_Quality
      topic0 \<or> v_Relation topic0 \<or> v_Acts topic0 \<or> v_Undergoes topic0 \<or> v_Where topic0 \<or>
      v_When topic0 \<or> v_Position topic0 \<or> v_WearingOrEquipment topic0"
  using assms by blast

end

text \<open>DM 39.3. The original declaration is @{thm [source] Substances39.analogy_across_all_genera_and_local_univocity}.\<close>
context
  fixes v_SameSenseAcrossAllCategories :: "bool"
    and v_CategoricalAccident :: "'s0 \<Rightarrow> bool"
    and v_IntrinsicallyModifiesBearer :: "'s0 \<Rightarrow> bool"
    and v_BothIntrinsicallyModifyABearer :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_SameSenseAsIntrinsicModification :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_a :: "'s0"
    and v_b :: "'s0"
    and v_q :: "'s0"
    and v_k :: "'s0"
begin

private lemma analogy_across_all_genera_and_local_univocity_canonical_check:
  assumes h_uniformity_test: "v_SameSenseAcrossAllCategories \<longrightarrow> (\<forall>v0::'s0.
      \<forall>v1::'s0. v_CategoricalAccident v0 \<longrightarrow> v_CategoricalAccident v1 \<longrightarrow>
      v_IntrinsicallyModifiesBearer v0 \<longleftrightarrow> v_IntrinsicallyModifiesBearer v1)"
    and h_intrinsic_example: "v_CategoricalAccident v_a"
    and h_external_example: "v_CategoricalAccident v_b"
    and h_intrinsic_determination: "v_IntrinsicallyModifiesBearer v_a"
    and h_external_determination: "\<not> v_IntrinsicallyModifiesBearer v_b"
    and h_two_intrinsic_forms: "v_BothIntrinsicallyModifyABearer v_q v_k"
    and h_restricted_common_sense: "\<forall>v0::'s0. \<forall>v1::'s0. v_BothIntrinsicallyModifyABearer v0 v1
      \<longrightarrow> v_SameSenseAsIntrinsicModification v0 v1"
  shows "\<not> v_SameSenseAcrossAllCategories \<and> v_SameSenseAsIntrinsicModification v_q v_k"
  by (insert assms; rule Substances39.analogy_across_all_genera_and_local_univocity; assumption)

lemma analogy_across_all_genera_and_local_univocity_premise_reduction:
  assumes h_uniformity_test: "v_SameSenseAcrossAllCategories \<longrightarrow> (\<forall>v0::'s0.
      \<forall>v1::'s0. v_CategoricalAccident v0 \<longrightarrow> v_CategoricalAccident v1 \<longrightarrow>
      v_IntrinsicallyModifiesBearer v0 \<longleftrightarrow> v_IntrinsicallyModifiesBearer v1)"
    and h_restricted_common_sense: "\<forall>v0::'s0. \<forall>v1::'s0. v_BothIntrinsicallyModifyABearer v0 v1
      \<longrightarrow> v_SameSenseAsIntrinsicModification v0 v1"
  shows "v_SameSenseAcrossAllCategories \<longrightarrow> (\<forall>v0::'s0. \<forall>v1::'s0.
      v_CategoricalAccident v0 \<longrightarrow> v_CategoricalAccident v1 \<longrightarrow>
      v_IntrinsicallyModifiesBearer v0 \<longrightarrow> v_IntrinsicallyModifiesBearer v1)"
  and "v_BothIntrinsicallyModifyABearer v_q v_k \<longrightarrow> v_SameSenseAsIntrinsicModification v_q v_k"
  using assms by blast+

lemma analogy_across_all_genera_and_local_univocity_with_reduced_premises:
  assumes h_uniformity_test: "v_SameSenseAcrossAllCategories \<longrightarrow> (\<forall>v0::'s0.
      \<forall>v1::'s0. v_CategoricalAccident v0 \<longrightarrow> v_CategoricalAccident v1 \<longrightarrow>
      v_IntrinsicallyModifiesBearer v0 \<longrightarrow> v_IntrinsicallyModifiesBearer v1)"
    and h_intrinsic_example: "v_CategoricalAccident v_a"
    and h_external_example: "v_CategoricalAccident v_b"
    and h_intrinsic_determination: "v_IntrinsicallyModifiesBearer v_a"
    and h_external_determination: "\<not> v_IntrinsicallyModifiesBearer v_b"
    and h_two_intrinsic_forms: "v_BothIntrinsicallyModifyABearer v_q v_k"
    and h_restricted_common_sense: "v_BothIntrinsicallyModifyABearer v_q v_k \<longrightarrow>
      v_SameSenseAsIntrinsicModification v_q v_k"
  shows "\<not> v_SameSenseAcrossAllCategories \<and> v_SameSenseAsIntrinsicModification v_q v_k"
  using assms by blast

lemma analogy_across_all_genera_and_local_univocity_recovers_uniformity_test:
  assumes h_uniformity_test: "v_SameSenseAcrossAllCategories \<longrightarrow> (\<forall>v0::'s0.
      \<forall>v1::'s0. v_CategoricalAccident v0 \<longrightarrow> v_CategoricalAccident v1 \<longrightarrow>
      v_IntrinsicallyModifiesBearer v0 \<longrightarrow> v_IntrinsicallyModifiesBearer v1)"
  shows "v_SameSenseAcrossAllCategories \<longrightarrow> (\<forall>v0::'s0. \<forall>v1::'s0.
      v_CategoricalAccident v0 \<longrightarrow> v_CategoricalAccident v1 \<longrightarrow>
      v_IntrinsicallyModifiesBearer v0 \<longleftrightarrow> v_IntrinsicallyModifiesBearer v1)"
  using assms by blast

end

text \<open>DM 40.1. The original declaration is @{thm [source] AccidentsXL.dm_40_1_divisibility_of_magnitude}.\<close>
context
  fixes v_magnitude :: "'s0 \<Rightarrow> bool"
    and v_potentialParts :: "'s0 \<Rightarrow> bool"
    and v_divisible :: "'s0 \<Rightarrow> bool"
    and v_discreteMultitude :: "'s0 \<Rightarrow> bool"
    and v_separateUnits :: "'s0 \<Rightarrow> bool"
    and v_countable :: "'s0 \<Rightarrow> bool"
    and v_divisibleByDesignation :: "'s0 \<Rightarrow> bool"
    and v_physicalMagnitude :: "'s0 \<Rightarrow> bool"
    and v_hasPartsThatCouldBeSeparate :: "'s0 \<Rightarrow> bool"
    and v_divisibleBySelection :: "'s0 \<Rightarrow> bool"
    and v_partsOnlyImplicit :: "'s0 \<Rightarrow> bool"
    and v_sharesBoundary :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_body :: "'s0"
    and v_left :: "'s0"
    and v_right :: "'s0"
    and v_number :: "'s0"
    and v_q :: "'s0"
begin

private lemma dm_40_1_divisibility_of_magnitude_canonical_check:
  assumes h_contiguous_parts: "v_magnitude v_body \<longrightarrow> v_sharesBoundary v_left v_right \<and>
      v_potentialParts v_body"
    and h_parts_allow_division: "v_potentialParts v_body \<longrightarrow> v_divisible v_body"
    and h_units_are_distinct: "v_discreteMultitude v_number \<longrightarrow> v_separateUnits v_number \<and>
      v_countable v_number"
    and h_counting_partitions: "v_countable v_number \<longrightarrow> v_divisibleByDesignation v_number"
    and h_quantity_criterion: "v_physicalMagnitude v_q \<longleftrightarrow> v_hasPartsThatCouldBeSeparate v_q
      \<and> v_divisibleBySelection v_q"
    and h_merely_virtual_parts: "v_partsOnlyImplicit v_q \<longrightarrow> \<not> v_hasPartsThatCouldBeSeparate
      v_q"
  shows "((v_magnitude v_body \<longrightarrow> v_divisible v_body \<and> v_sharesBoundary v_left v_right)
      \<and> (v_discreteMultitude v_number \<longrightarrow> v_separateUnits v_number \<and>
      v_divisibleByDesignation v_number)) \<and> (v_partsOnlyImplicit v_q \<longrightarrow> \<not>
      v_physicalMagnitude v_q)"
  by (insert assms; rule AccidentsXL.dm_40_1_divisibility_of_magnitude; assumption)

lemma dm_40_1_divisibility_of_magnitude_premise_reduction:
  assumes h_quantity_criterion: "v_physicalMagnitude v_q \<longleftrightarrow> v_hasPartsThatCouldBeSeparate v_q
      \<and> v_divisibleBySelection v_q"
  shows "v_physicalMagnitude v_q \<longrightarrow> v_hasPartsThatCouldBeSeparate v_q"
  using assms by blast+

lemma dm_40_1_divisibility_of_magnitude_with_reduced_premises:
  assumes h_contiguous_parts: "v_magnitude v_body \<longrightarrow> v_sharesBoundary v_left v_right \<and>
      v_potentialParts v_body"
    and h_parts_allow_division: "v_potentialParts v_body \<longrightarrow> v_divisible v_body"
    and h_units_are_distinct: "v_discreteMultitude v_number \<longrightarrow> v_separateUnits v_number \<and>
      v_countable v_number"
    and h_counting_partitions: "v_countable v_number \<longrightarrow> v_divisibleByDesignation v_number"
    and h_quantity_criterion: "v_physicalMagnitude v_q \<longrightarrow> v_hasPartsThatCouldBeSeparate v_q"
    and h_merely_virtual_parts: "v_partsOnlyImplicit v_q \<longrightarrow> \<not> v_hasPartsThatCouldBeSeparate
      v_q"
  shows "((v_magnitude v_body \<longrightarrow> v_divisible v_body \<and> v_sharesBoundary v_left v_right)
      \<and> (v_discreteMultitude v_number \<longrightarrow> v_separateUnits v_number \<and>
      v_divisibleByDesignation v_number)) \<and> (v_partsOnlyImplicit v_q \<longrightarrow> \<not>
      v_physicalMagnitude v_q)"
  using assms by blast

end

text \<open>DM 40.4. The original declaration is @{thm [source] AccidentsXL.dm_40_4_aptitudinal_extension}.\<close>
context
  fixes v_hasQuantity :: "'s0 \<Rightarrow> bool"
    and v_canOccupyDistinctPlaces :: "'s0 \<Rightarrow> bool"
    and v_spatiallySpread :: "'s0 \<Rightarrow> bool"
    and v_spreadIsNecessary :: "'s0 \<Rightarrow> bool"
    and v_hasMaterialParts :: "'s0 \<Rightarrow> bool"
    and v_hasNumericallyDistinctParts :: "'s0 \<Rightarrow> bool"
    and v_bearsQuantitativeExtension :: "'s0 \<Rightarrow> bool"
    and v_hasCapacityForDistinctLocations :: "'s0 \<Rightarrow> bool"
    and v_physicalDivisibility :: "'s0 \<Rightarrow> bool"
    and v_body :: "'s0"
    and v_m :: "'s0"
begin

private lemma dm_40_4_aptitudinal_extension_canonical_check:
  assumes h_quantity_gives_capacity: "v_hasQuantity v_body \<longrightarrow> v_canOccupyDistinctPlaces v_body"
    and h_extended_body: "v_hasQuantity v_body"
    and h_spatial_separation_suspended: "\<not> v_spatiallySpread v_body"
    and h_necessity_test: "v_spreadIsNecessary v_body \<longrightarrow> v_canOccupyDistinctPlaces v_body
      \<longrightarrow> v_spatiallySpread v_body"
    and h_material_parts_are_distinct: "v_hasMaterialParts v_m \<longrightarrow> v_hasNumericallyDistinctParts
      v_m"
    and h_capacity_for_distinct_places: "v_bearsQuantitativeExtension v_m \<longleftrightarrow>
      v_hasCapacityForDistinctLocations v_m"
    and h_divisibility_requires_capacity: "v_physicalDivisibility v_m \<longrightarrow>
      v_hasCapacityForDistinctLocations v_m"
  shows "(v_canOccupyDistinctPlaces v_body \<and> \<not> v_spreadIsNecessary v_body) \<and> (v_hasMaterialParts
      v_m \<longrightarrow> v_hasNumericallyDistinctParts v_m) \<and> (v_physicalDivisibility v_m
      \<longrightarrow> v_bearsQuantitativeExtension v_m)"
  by (insert assms; rule AccidentsXL.dm_40_4_aptitudinal_extension; assumption)

lemma dm_40_4_aptitudinal_extension_premise_reduction:
  assumes h_capacity_for_distinct_places: "v_bearsQuantitativeExtension v_m \<longleftrightarrow>
      v_hasCapacityForDistinctLocations v_m"
  shows "v_hasCapacityForDistinctLocations v_m \<longrightarrow> v_bearsQuantitativeExtension v_m"
  using assms by blast+

lemma dm_40_4_aptitudinal_extension_with_reduced_premises:
  assumes h_quantity_gives_capacity: "v_hasQuantity v_body \<longrightarrow> v_canOccupyDistinctPlaces v_body"
    and h_extended_body: "v_hasQuantity v_body"
    and h_spatial_separation_suspended: "\<not> v_spatiallySpread v_body"
    and h_necessity_test: "v_spreadIsNecessary v_body \<longrightarrow> v_canOccupyDistinctPlaces v_body
      \<longrightarrow> v_spatiallySpread v_body"
    and h_material_parts_are_distinct: "v_hasMaterialParts v_m \<longrightarrow> v_hasNumericallyDistinctParts
      v_m"
    and h_capacity_for_distinct_places: "v_hasCapacityForDistinctLocations v_m \<longrightarrow>
      v_bearsQuantitativeExtension v_m"
    and h_divisibility_requires_capacity: "v_physicalDivisibility v_m \<longrightarrow>
      v_hasCapacityForDistinctLocations v_m"
  shows "(v_canOccupyDistinctPlaces v_body \<and> \<not> v_spreadIsNecessary v_body) \<and> (v_hasMaterialParts
      v_m \<longrightarrow> v_hasNumericallyDistinctParts v_m) \<and> (v_physicalDivisibility v_m
      \<longrightarrow> v_bearsQuantitativeExtension v_m)"
  using assms by blast

end

text \<open>DM 40.6. The original declaration is @{thm [source] AccidentsXL.dm_40_6_dimensional_species}.\<close>
context
  fixes v_hasBreadth :: "'s0 \<Rightarrow> bool"
    and v_hasDepth :: "'s0 \<Rightarrow> bool"
    and v_extendedMagnitude :: "'s0 \<Rightarrow> bool"
    and v_continuousQuantity :: "'s0 \<Rightarrow> bool"
    and v_sameSpecies :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_line :: "'s0"
    and v_surface :: "'s0"
    and v_solid :: "'s0"
    and v_tip :: "'s0"
begin

private lemma dm_40_6_dimensional_species_canonical_check:
  assumes h_dimensional_invariance: "\<forall>v0::'s0. \<forall>v1::'s0. v_sameSpecies v0 v1 \<longrightarrow>
      (v_hasBreadth v0 \<longleftrightarrow> v_hasBreadth v1) \<and> (v_hasDepth v0 \<longleftrightarrow>
      v_hasDepth v1)"
    and h_breadth_conditions: "\<not> v_hasBreadth v_line \<and> v_hasBreadth v_surface \<and> v_hasBreadth
      v_solid"
    and h_depth_conditions: "\<not> v_hasDepth v_surface \<and> v_hasDepth v_solid"
    and h_extended_examples: "v_extendedMagnitude v_line \<and> v_extendedMagnitude v_surface \<and>
      v_extendedMagnitude v_solid"
    and h_quantity_criterion: "\<forall>v0::'s0. v_continuousQuantity v0 \<longleftrightarrow>
      v_extendedMagnitude v0"
    and h_point_has_no_extension: "\<not> v_extendedMagnitude v_tip"
  shows "(v_continuousQuantity v_line \<and> v_continuousQuantity v_surface \<and> v_continuousQuantity v_solid
      \<and> \<not> v_continuousQuantity v_tip) \<and> \<not> v_sameSpecies v_line v_surface \<and> \<not>
      v_sameSpecies v_line v_solid \<and> \<not> v_sameSpecies v_surface v_solid"
  by (insert assms; rule AccidentsXL.dm_40_6_dimensional_species; assumption)

lemma dm_40_6_dimensional_species_premise_reduction:
  assumes h_dimensional_invariance: "\<forall>v0::'s0. \<forall>v1::'s0. v_sameSpecies v0 v1 \<longrightarrow>
      (v_hasBreadth v0 \<longleftrightarrow> v_hasBreadth v1) \<and> (v_hasDepth v0 \<longleftrightarrow>
      v_hasDepth v1)"
    and h_quantity_criterion: "\<forall>v0::'s0. v_continuousQuantity v0 \<longleftrightarrow>
      v_extendedMagnitude v0"
  shows "(v_sameSpecies v_line v_surface \<longrightarrow> v_hasBreadth v_surface \<longrightarrow> v_hasBreadth
      v_line) \<and> (v_sameSpecies v_line v_solid \<longrightarrow> v_hasBreadth v_solid \<longrightarrow>
      v_hasBreadth v_line) \<and> (v_sameSpecies v_surface v_solid \<longrightarrow> v_hasDepth v_solid
      \<longrightarrow> v_hasDepth v_surface)"
  and "(v_extendedMagnitude v_line \<longrightarrow> v_continuousQuantity v_line) \<and> (v_extendedMagnitude
      v_surface \<longrightarrow> v_continuousQuantity v_surface) \<and> (v_extendedMagnitude v_solid
      \<longrightarrow> v_continuousQuantity v_solid) \<and> (v_continuousQuantity v_tip \<longrightarrow>
      v_extendedMagnitude v_tip)"
  using assms by blast+

lemma dm_40_6_dimensional_species_with_reduced_premises:
  assumes h_dimensional_invariance: "(v_sameSpecies v_line v_surface \<longrightarrow> v_hasBreadth v_surface
      \<longrightarrow> v_hasBreadth v_line) \<and> (v_sameSpecies v_line v_solid \<longrightarrow> v_hasBreadth
      v_solid \<longrightarrow> v_hasBreadth v_line) \<and> (v_sameSpecies v_surface v_solid \<longrightarrow>
      v_hasDepth v_solid \<longrightarrow> v_hasDepth v_surface)"
    and h_breadth_conditions: "\<not> v_hasBreadth v_line \<and> v_hasBreadth v_surface \<and> v_hasBreadth
      v_solid"
    and h_depth_conditions: "\<not> v_hasDepth v_surface \<and> v_hasDepth v_solid"
    and h_extended_examples: "v_extendedMagnitude v_line \<and> v_extendedMagnitude v_surface \<and>
      v_extendedMagnitude v_solid"
    and h_quantity_criterion: "(v_extendedMagnitude v_line \<longrightarrow> v_continuousQuantity v_line) \<and>
      (v_extendedMagnitude v_surface \<longrightarrow> v_continuousQuantity v_surface) \<and>
      (v_extendedMagnitude v_solid \<longrightarrow> v_continuousQuantity v_solid) \<and> (v_continuousQuantity
      v_tip \<longrightarrow> v_extendedMagnitude v_tip)"
    and h_point_has_no_extension: "\<not> v_extendedMagnitude v_tip"
  shows "(v_continuousQuantity v_line \<and> v_continuousQuantity v_surface \<and> v_continuousQuantity v_solid
      \<and> \<not> v_continuousQuantity v_tip) \<and> \<not> v_sameSpecies v_line v_surface \<and> \<not>
      v_sameSpecies v_line v_solid \<and> \<not> v_sameSpecies v_surface v_solid"
  using assms by blast

end

text \<open>DM 43.3. The original declaration is @{thm [source] AccidentsXLIII.dm_43_3_proximate_operative_principle}.\<close>
context
  fixes v_operativeCapacity :: "'s0 \<Rightarrow> bool"
    and v_quality :: "'s0 \<Rightarrow> bool"
    and v_proximate :: "'s0 \<Rightarrow> bool"
    and v_orderedPrimarilyToOperation :: "'s0 \<Rightarrow> bool"
    and v_remoteOnly :: "'s0 \<Rightarrow> bool"
    and v_onlyIncidentallyActs :: "'s0 \<Rightarrow> bool"
    and v_p :: "'s0"
begin

private lemma dm_43_3_proximate_operative_principle_canonical_check:
  assumes h_power_criterion: "v_operativeCapacity v_p \<longleftrightarrow> v_quality v_p \<and> v_proximate v_p
      \<and> v_orderedPrimarilyToOperation v_p"
    and h_remote_source: "v_remoteOnly v_p \<longrightarrow> \<not> v_proximate v_p"
    and h_incidental_contribution: "v_onlyIncidentallyActs v_p \<longrightarrow> \<not>
      v_orderedPrimarilyToOperation v_p"
  shows "v_remoteOnly v_p \<or> v_onlyIncidentallyActs v_p \<longrightarrow> \<not> v_operativeCapacity v_p"
  by (insert assms; rule AccidentsXLIII.dm_43_3_proximate_operative_principle; assumption)

lemma dm_43_3_proximate_operative_principle_premise_reduction:
  assumes h_power_criterion: "v_operativeCapacity v_p \<longleftrightarrow> v_quality v_p \<and> v_proximate v_p
      \<and> v_orderedPrimarilyToOperation v_p"
  shows "v_operativeCapacity v_p \<longrightarrow> v_proximate v_p \<and> v_orderedPrimarilyToOperation v_p"
  using assms by blast+

lemma dm_43_3_proximate_operative_principle_with_reduced_premises:
  assumes h_power_criterion: "v_operativeCapacity v_p \<longrightarrow> v_proximate v_p \<and>
      v_orderedPrimarilyToOperation v_p"
    and h_remote_source: "v_remoteOnly v_p \<longrightarrow> \<not> v_proximate v_p"
    and h_incidental_contribution: "v_onlyIncidentallyActs v_p \<longrightarrow> \<not>
      v_orderedPrimarilyToOperation v_p"
  shows "v_remoteOnly v_p \<or> v_onlyIncidentallyActs v_p \<longrightarrow> \<not> v_operativeCapacity v_p"
  using assms by blast

lemma dm_43_3_proximate_operative_principle_recovers_power_criterion:
  assumes h_power_criterion: "v_operativeCapacity v_p \<longrightarrow> v_proximate v_p \<and>
      v_orderedPrimarilyToOperation v_p"
    and h_remote_source: "v_remoteOnly v_p \<longrightarrow> \<not> v_proximate v_p"
    and h_incidental_contribution: "v_onlyIncidentallyActs v_p \<longrightarrow> \<not>
      v_orderedPrimarilyToOperation v_p"
    and h_remoteOrIncidental: "v_remoteOnly v_p \<or> v_onlyIncidentallyActs v_p"
  shows "v_operativeCapacity v_p \<longleftrightarrow> v_quality v_p \<and> v_proximate v_p \<and>
      v_orderedPrimarilyToOperation v_p"
  using assms by blast

end

text \<open>DM 44.7. The original declaration is @{thm [source] AccidentsXLIV.dm_44_7_proper_acts_of_a_habit}.\<close>
context
  fixes v_directlyProduces :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_modifiesCapacity :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_actOf :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_resemblesSource :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_withinAcquiredCausalRange :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_h :: "'s0"
    and v_a :: "'s0"
    and v_f :: "'s0"
begin

private lemma dm_44_7_proper_acts_of_a_habit_canonical_check:
  assumes h_same_acting_capacity: "v_directlyProduces v_h v_a \<longrightarrow> v_modifiesCapacity v_h v_f
      \<and> v_actOf v_a v_f"
    and h_fits_causal_range: "v_directlyProduces v_h v_a \<longrightarrow> v_resemblesSource v_a v_h \<or>
      v_withinAcquiredCausalRange v_a v_h"
    and h_direct_conditions_fail: "\<not> v_modifiesCapacity v_h v_f \<or> \<not> v_resemblesSource v_a v_h
      \<and> \<not> v_withinAcquiredCausalRange v_a v_h"
  shows "\<not> v_directlyProduces v_h v_a"
  by (insert assms; rule AccidentsXLIV.dm_44_7_proper_acts_of_a_habit; assumption)

lemma dm_44_7_proper_acts_of_a_habit_premise_reduction:
  assumes h_same_acting_capacity: "v_directlyProduces v_h v_a \<longrightarrow> v_modifiesCapacity v_h v_f
      \<and> v_actOf v_a v_f"
  shows "v_directlyProduces v_h v_a \<longrightarrow> v_modifiesCapacity v_h v_f"
  using assms by blast+

lemma dm_44_7_proper_acts_of_a_habit_with_reduced_premises:
  assumes h_same_acting_capacity: "v_directlyProduces v_h v_a \<longrightarrow> v_modifiesCapacity v_h v_f"
    and h_fits_causal_range: "v_directlyProduces v_h v_a \<longrightarrow> v_resemblesSource v_a v_h \<or>
      v_withinAcquiredCausalRange v_a v_h"
    and h_direct_conditions_fail: "\<not> v_modifiesCapacity v_h v_f \<or> \<not> v_resemblesSource v_a v_h
      \<and> \<not> v_withinAcquiredCausalRange v_a v_h"
  shows "\<not> v_directlyProduces v_h v_a"
  using assms by blast

lemma dm_44_7_proper_acts_of_a_habit_recovers_same_acting_capacity:
  assumes h_same_acting_capacity: "v_directlyProduces v_h v_a \<longrightarrow> v_modifiesCapacity v_h v_f"
    and h_fits_causal_range: "v_directlyProduces v_h v_a \<longrightarrow> v_resemblesSource v_a v_h \<or>
      v_withinAcquiredCausalRange v_a v_h"
    and h_direct_conditions_fail: "\<not> v_modifiesCapacity v_h v_f \<or> \<not> v_resemblesSource v_a v_h
      \<and> \<not> v_withinAcquiredCausalRange v_a v_h"
  shows "v_directlyProduces v_h v_a \<longrightarrow> v_modifiesCapacity v_h v_f \<and> v_actOf v_a v_f"
  using assms by blast

end

text \<open>DM 45.2. The original declaration is @{thm [source] AccidentsXLV.dm_45_2_strict_contrariety}.\<close>
context
  fixes v_strictContraries :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_positiveExtremes :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_maximallyDistant :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_mutuallyExpel :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_mereCorrelatives :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_privativePair :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_a :: "'s0"
    and v_b :: "'s0"
begin

private lemma dm_45_2_strict_contrariety_canonical_check:
  assumes h_requirements_for_contraries: "v_strictContraries v_a v_b \<longrightarrow> v_positiveExtremes v_a
      v_b \<and> v_maximallyDistant v_a v_b \<and> v_mutuallyExpel v_a v_b"
    and h_correlatives_can_coexist: "v_mereCorrelatives v_a v_b \<longrightarrow> \<not> v_mutuallyExpel v_a
      v_b"
    and h_privation_is_absence: "v_privativePair v_a v_b \<longrightarrow> \<not> v_positiveExtremes v_a v_b"
  shows "v_mereCorrelatives v_a v_b \<or> v_privativePair v_a v_b \<longrightarrow> \<not> v_strictContraries
      v_a v_b"
  by (insert assms; rule AccidentsXLV.dm_45_2_strict_contrariety; assumption)

lemma dm_45_2_strict_contrariety_premise_reduction:
  assumes h_requirements_for_contraries: "v_strictContraries v_a v_b \<longrightarrow> v_positiveExtremes v_a
      v_b \<and> v_maximallyDistant v_a v_b \<and> v_mutuallyExpel v_a v_b"
  shows "v_strictContraries v_a v_b \<longrightarrow> v_positiveExtremes v_a v_b \<and> v_mutuallyExpel v_a v_b"
  using assms by blast+

lemma dm_45_2_strict_contrariety_with_reduced_premises:
  assumes h_requirements_for_contraries: "v_strictContraries v_a v_b \<longrightarrow> v_positiveExtremes v_a
      v_b \<and> v_mutuallyExpel v_a v_b"
    and h_correlatives_can_coexist: "v_mereCorrelatives v_a v_b \<longrightarrow> \<not> v_mutuallyExpel v_a
      v_b"
    and h_privation_is_absence: "v_privativePair v_a v_b \<longrightarrow> \<not> v_positiveExtremes v_a v_b"
  shows "v_mereCorrelatives v_a v_b \<or> v_privativePair v_a v_b \<longrightarrow> \<not> v_strictContraries
      v_a v_b"
  using assms by blast

lemma dm_45_2_strict_contrariety_recovers_requirements_for_contraries:
  assumes h_requirements_for_contraries: "v_strictContraries v_a v_b \<longrightarrow> v_positiveExtremes v_a
      v_b \<and> v_mutuallyExpel v_a v_b"
    and h_correlatives_can_coexist: "v_mereCorrelatives v_a v_b \<longrightarrow> \<not> v_mutuallyExpel v_a
      v_b"
    and h_privation_is_absence: "v_privativePair v_a v_b \<longrightarrow> \<not> v_positiveExtremes v_a v_b"
    and h_correlativeOrPrivative: "v_mereCorrelatives v_a v_b \<or> v_privativePair v_a v_b"
  shows "v_strictContraries v_a v_b \<longrightarrow> v_positiveExtremes v_a v_b \<and> v_maximallyDistant v_a
      v_b \<and> v_mutuallyExpel v_a v_b"
  using assms by blast

end

text \<open>DM 47.15. The original declaration is @{thm [source] AccidentsXLVII.dm_47_15_asymmetric_real_relations}.\<close>
context
  fixes v_knowledgeOf :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_realReference :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_objectiveConverseRelation :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_creatureDependsOn :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_realInBothDirections :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_k :: "'s0"
    and v_obj :: "'s0"
    and v_c :: "'s0"
    and v_g :: "'s0"
begin

private lemma dm_47_15_asymmetric_real_relations_canonical_check:
  assumes h_intentional_asymmetry: "v_knowledgeOf v_k v_obj \<longrightarrow> v_realReference v_k v_obj \<and>
      \<not> v_objectiveConverseRelation v_obj v_k"
    and h_causal_asymmetry: "v_creatureDependsOn v_c v_g \<longrightarrow> v_realReference v_c v_g \<and> \<not>
      v_objectiveConverseRelation v_g v_c"
    and h_mutuality_criterion: "\<forall>v0::'s0. \<forall>v1::'s0. v_realInBothDirections v0 v1
      \<longleftrightarrow> v_realReference v0 v1 \<and> v_objectiveConverseRelation v1 v0"
  shows "(v_knowledgeOf v_k v_obj \<longrightarrow> \<not> v_realInBothDirections v_k v_obj) \<and>
      (v_creatureDependsOn v_c v_g \<longrightarrow> \<not> v_realInBothDirections v_c v_g)"
  by (insert assms; rule AccidentsXLVII.dm_47_15_asymmetric_real_relations; assumption)

lemma dm_47_15_asymmetric_real_relations_premise_reduction:
  assumes h_intentional_asymmetry: "v_knowledgeOf v_k v_obj \<longrightarrow> v_realReference v_k v_obj \<and>
      \<not> v_objectiveConverseRelation v_obj v_k"
    and h_causal_asymmetry: "v_creatureDependsOn v_c v_g \<longrightarrow> v_realReference v_c v_g \<and> \<not>
      v_objectiveConverseRelation v_g v_c"
    and h_mutuality_criterion: "\<forall>v0::'s0. \<forall>v1::'s0. v_realInBothDirections v0 v1
      \<longleftrightarrow> v_realReference v0 v1 \<and> v_objectiveConverseRelation v1 v0"
  shows "v_knowledgeOf v_k v_obj \<longrightarrow> \<not> v_objectiveConverseRelation v_obj v_k"
  and "v_creatureDependsOn v_c v_g \<longrightarrow> \<not> v_objectiveConverseRelation v_g v_c"
  and "(v_realInBothDirections v_k v_obj \<longrightarrow> v_objectiveConverseRelation v_obj v_k) \<and>
      (v_realInBothDirections v_c v_g \<longrightarrow> v_objectiveConverseRelation v_g v_c)"
  using assms by blast+

lemma dm_47_15_asymmetric_real_relations_with_reduced_premises:
  assumes h_intentional_asymmetry: "v_knowledgeOf v_k v_obj \<longrightarrow> \<not> v_objectiveConverseRelation
      v_obj v_k"
    and h_causal_asymmetry: "v_creatureDependsOn v_c v_g \<longrightarrow> \<not> v_objectiveConverseRelation
      v_g v_c"
    and h_mutuality_criterion: "(v_realInBothDirections v_k v_obj \<longrightarrow> v_objectiveConverseRelation
      v_obj v_k) \<and> (v_realInBothDirections v_c v_g \<longrightarrow> v_objectiveConverseRelation v_g v_c)"
  shows "(v_knowledgeOf v_k v_obj \<longrightarrow> \<not> v_realInBothDirections v_k v_obj) \<and>
      (v_creatureDependsOn v_c v_g \<longrightarrow> \<not> v_realInBothDirections v_c v_g)"
  using assms by blast

end

text \<open>DM 47.16. The original declaration is @{thm [source] AccidentsXLVII.dm_47_16_absolute_ground_as_terminus}.\<close>
context
  fixes v_oneWayRelation :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_existingCounterpart :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_converseExists :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_converseRequiredForCounterpart :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_twoWayWithIntrinsicGround :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_intrinsicFeatureIsCounterpart :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_r :: "'s0"
    and v_t :: "'s0"
begin

private lemma dm_47_16_absolute_ground_as_terminus_canonical_check:
  assumes h_one_way_relation: "v_oneWayRelation v_r v_t \<longrightarrow> v_existingCounterpart v_r v_t \<and>
      \<not> v_converseExists v_t v_r"
    and h_converse_requirement: "v_converseRequiredForCounterpart v_r v_t \<longrightarrow> v_converseExists v_t
      v_r"
    and h_ground_in_mutual_case: "v_twoWayWithIntrinsicGround v_r v_t \<longrightarrow> v_existingCounterpart
      v_r v_t \<and> v_intrinsicFeatureIsCounterpart v_t v_r"
  shows "(v_oneWayRelation v_r v_t \<longrightarrow> v_existingCounterpart v_r v_t \<and> \<not>
      v_converseRequiredForCounterpart v_r v_t) \<and> (v_twoWayWithIntrinsicGround v_r v_t \<longrightarrow>
      v_intrinsicFeatureIsCounterpart v_t v_r)"
  by (insert assms; rule AccidentsXLVII.dm_47_16_absolute_ground_as_terminus; assumption)

lemma dm_47_16_absolute_ground_as_terminus_premise_reduction:
  assumes h_ground_in_mutual_case: "v_twoWayWithIntrinsicGround v_r v_t \<longrightarrow> v_existingCounterpart
      v_r v_t \<and> v_intrinsicFeatureIsCounterpart v_t v_r"
  shows "v_twoWayWithIntrinsicGround v_r v_t \<longrightarrow> v_intrinsicFeatureIsCounterpart v_t v_r"
  using assms by blast+

lemma dm_47_16_absolute_ground_as_terminus_with_reduced_premises:
  assumes h_one_way_relation: "v_oneWayRelation v_r v_t \<longrightarrow> v_existingCounterpart v_r v_t \<and>
      \<not> v_converseExists v_t v_r"
    and h_converse_requirement: "v_converseRequiredForCounterpart v_r v_t \<longrightarrow> v_converseExists v_t
      v_r"
    and h_ground_in_mutual_case: "v_twoWayWithIntrinsicGround v_r v_t \<longrightarrow>
      v_intrinsicFeatureIsCounterpart v_t v_r"
  shows "(v_oneWayRelation v_r v_t \<longrightarrow> v_existingCounterpart v_r v_t \<and> \<not>
      v_converseRequiredForCounterpart v_r v_t) \<and> (v_twoWayWithIntrinsicGround v_r v_t \<longrightarrow>
      v_intrinsicFeatureIsCounterpart v_t v_r)"
  using assms by blast

end

text \<open>DM 47.17. The original declaration is @{thm [source] AccidentsXLVII.dm_47_17_one_father_two_terms}.\<close>
context
  fixes v_categoricalRelation :: "'s0 \<Rightarrow> bool"
    and v_merelyRelates :: "'s0 \<Rightarrow> bool"
    and v_hasClassifyingGround :: "'s0 \<Rightarrow> bool"
    and v_unityGround :: "'s0 \<Rightarrow> bool"
    and v_powerGround :: "'s0 \<Rightarrow> bool"
    and v_measureGround :: "'s0 \<Rightarrow> bool"
    and v_fatherhoodExistsAt :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_sameRelationalInstance :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_first :: "'s0"
    and v_after :: "'s0"
    and v_second :: "'s0"
    and v_w :: "'s0"
begin

private lemma dm_47_17_one_father_two_terms_canonical_check:
  assumes h_first_relation_persists: "v_fatherhoodExistsAt v_first v_after"
    and h_second_relation_ceases: "\<not> v_fatherhoodExistsAt v_second v_after"
    and h_identity_preserves_existence: "v_sameRelationalInstance v_first v_second \<longrightarrow>
      v_fatherhoodExistsAt v_first v_after \<longleftrightarrow> v_fatherhoodExistsAt v_second v_after"
    and h_relational_ground: "v_categoricalRelation v_w \<longrightarrow> v_merelyRelates v_w \<and>
      v_hasClassifyingGround v_w"
    and h_division_of_grounds: "v_hasClassifyingGround v_w \<longrightarrow> v_unityGround v_w \<or>
      v_powerGround v_w \<or> v_measureGround v_w"
  shows "\<not> v_sameRelationalInstance v_first v_second \<and> (v_categoricalRelation v_w \<longrightarrow>
      v_merelyRelates v_w \<and> (v_unityGround v_w \<or> v_powerGround v_w \<or> v_measureGround v_w))"
  by (insert assms; rule AccidentsXLVII.dm_47_17_one_father_two_terms; assumption)

lemma dm_47_17_one_father_two_terms_premise_reduction:
  assumes h_identity_preserves_existence: "v_sameRelationalInstance v_first v_second \<longrightarrow>
      v_fatherhoodExistsAt v_first v_after \<longleftrightarrow> v_fatherhoodExistsAt v_second v_after"
  shows "v_sameRelationalInstance v_first v_second \<longrightarrow> v_fatherhoodExistsAt v_first v_after
      \<longrightarrow> v_fatherhoodExistsAt v_second v_after"
  using assms by blast+

lemma dm_47_17_one_father_two_terms_with_reduced_premises:
  assumes h_first_relation_persists: "v_fatherhoodExistsAt v_first v_after"
    and h_second_relation_ceases: "\<not> v_fatherhoodExistsAt v_second v_after"
    and h_identity_preserves_existence: "v_sameRelationalInstance v_first v_second \<longrightarrow>
      v_fatherhoodExistsAt v_first v_after \<longrightarrow> v_fatherhoodExistsAt v_second v_after"
    and h_relational_ground: "v_categoricalRelation v_w \<longrightarrow> v_merelyRelates v_w \<and>
      v_hasClassifyingGround v_w"
    and h_division_of_grounds: "v_hasClassifyingGround v_w \<longrightarrow> v_unityGround v_w \<or>
      v_powerGround v_w \<or> v_measureGround v_w"
  shows "\<not> v_sameRelationalInstance v_first v_second \<and> (v_categoricalRelation v_w \<longrightarrow>
      v_merelyRelates v_w \<and> (v_unityGround v_w \<or> v_powerGround v_w \<or> v_measureGround v_w))"
  using assms by blast

lemma dm_47_17_one_father_two_terms_recovers_identity_preserves_existence:
  assumes h_first_relation_persists: "v_fatherhoodExistsAt v_first v_after"
    and h_second_relation_ceases: "\<not> v_fatherhoodExistsAt v_second v_after"
    and h_identity_preserves_existence: "v_sameRelationalInstance v_first v_second \<longrightarrow>
      v_fatherhoodExistsAt v_first v_after \<longrightarrow> v_fatherhoodExistsAt v_second v_after"
  shows "v_sameRelationalInstance v_first v_second \<longrightarrow> v_fatherhoodExistsAt v_first v_after
      \<longleftrightarrow> v_fatherhoodExistsAt v_second v_after"
  using assms by blast

end

text \<open>DM 48.3. The original declaration is @{thm [source] AccidentsXLVIII.dm_48_3_specification_by_terminus}.\<close>
context
  fixes v_sameKindOfOutcome :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_sameNaturalModeOfProduction :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_sameSpecificationOfOutcome :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_differentActionKinds :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_distinctSources :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_sameIndividualAction :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_sameSource :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_sameParticularOutcome :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_a :: "'s0"
    and v_b :: "'s0"
begin

private lemma dm_48_3_specification_by_terminus_canonical_check:
  assumes h_sameness_of_outcome: "v_sameKindOfOutcome v_a v_b \<and> v_sameNaturalModeOfProduction v_a v_b
      \<longrightarrow> v_sameSpecificationOfOutcome v_a v_b"
    and h_kind_depends_on_outcome: "v_differentActionKinds v_a v_b \<longrightarrow> \<not>
      v_sameSpecificationOfOutcome v_a v_b"
    and h_sources_differ: "v_distinctSources v_a v_b"
    and h_identity_requires_source: "v_sameIndividualAction v_a v_b \<longrightarrow> v_sameSource v_a v_b
      \<and> v_sameParticularOutcome v_a v_b"
    and h_distinct_sources: "v_distinctSources v_a v_b \<longrightarrow> \<not> v_sameSource v_a v_b"
  shows "(v_sameKindOfOutcome v_a v_b \<and> v_sameNaturalModeOfProduction v_a v_b \<longrightarrow>
      v_distinctSources v_a v_b \<and> \<not> v_differentActionKinds v_a v_b) \<and> \<not>
      v_sameIndividualAction v_a v_b"
  by (insert assms; rule AccidentsXLVIII.dm_48_3_specification_by_terminus; assumption)

lemma dm_48_3_specification_by_terminus_premise_reduction:
  assumes h_identity_requires_source: "v_sameIndividualAction v_a v_b \<longrightarrow> v_sameSource v_a v_b
      \<and> v_sameParticularOutcome v_a v_b"
  shows "v_sameIndividualAction v_a v_b \<longrightarrow> v_sameSource v_a v_b"
  using assms by blast+

lemma dm_48_3_specification_by_terminus_with_reduced_premises:
  assumes h_sameness_of_outcome: "v_sameKindOfOutcome v_a v_b \<and> v_sameNaturalModeOfProduction v_a v_b
      \<longrightarrow> v_sameSpecificationOfOutcome v_a v_b"
    and h_kind_depends_on_outcome: "v_differentActionKinds v_a v_b \<longrightarrow> \<not>
      v_sameSpecificationOfOutcome v_a v_b"
    and h_sources_differ: "v_distinctSources v_a v_b"
    and h_identity_requires_source: "v_sameIndividualAction v_a v_b \<longrightarrow> v_sameSource v_a v_b"
    and h_distinct_sources: "v_distinctSources v_a v_b \<longrightarrow> \<not> v_sameSource v_a v_b"
  shows "(v_sameKindOfOutcome v_a v_b \<and> v_sameNaturalModeOfProduction v_a v_b \<longrightarrow>
      v_distinctSources v_a v_b \<and> \<not> v_differentActionKinds v_a v_b) \<and> \<not>
      v_sameIndividualAction v_a v_b"
  using assms by blast

lemma dm_48_3_specification_by_terminus_recovers_identity_requires_source:
  assumes h_sources_differ: "v_distinctSources v_a v_b"
    and h_identity_requires_source: "v_sameIndividualAction v_a v_b \<longrightarrow> v_sameSource v_a v_b"
    and h_distinct_sources: "v_distinctSources v_a v_b \<longrightarrow> \<not> v_sameSource v_a v_b"
  shows "v_sameIndividualAction v_a v_b \<longrightarrow> v_sameSource v_a v_b \<and> v_sameParticularOutcome
      v_a v_b"
  using assms by blast

end

text \<open>DM 50.3. The original declaration is @{thm [source] AccidentsL.dm_50_3_eternity_and_necessary_duration}.\<close>
context
  fixes v_strictEternity :: "'s0 \<Rightarrow> bool"
    and v_independent :: "'s0 \<Rightarrow> bool"
    and v_intrinsicallyNecessary :: "'s0 \<Rightarrow> bool"
    and v_cannotChangeUnderAnyPower :: "'s0 \<Rightarrow> bool"
    and v_naturallyIndestructibleCreature :: "'s0 \<Rightarrow> bool"
    and v_x :: "'s0"
    and v_y :: "'s0"
begin

private lemma dm_50_3_eternity_and_necessary_duration_canonical_check:
  assumes h_conditions_of_eternity: "\<forall>v0::'s0. v_strictEternity v0 \<longrightarrow> v_independent v0
      \<and> v_intrinsicallyNecessary v0"
    and h_immutability: "v_intrinsicallyNecessary v_x \<and> v_independent v_x \<longrightarrow>
      v_cannotChangeUnderAnyPower v_x"
    and h_dependent_creature: "v_naturallyIndestructibleCreature v_y \<longrightarrow> \<not> v_independent v_y"
  shows "(v_strictEternity v_x \<longrightarrow> v_cannotChangeUnderAnyPower v_x) \<and>
      (v_naturallyIndestructibleCreature v_y \<longrightarrow> \<not> v_strictEternity v_y)"
  by (insert assms; rule AccidentsL.dm_50_3_eternity_and_necessary_duration; assumption)

lemma dm_50_3_eternity_and_necessary_duration_premise_reduction:
  assumes h_conditions_of_eternity: "\<forall>v0::'s0. v_strictEternity v0 \<longrightarrow> v_independent v0
      \<and> v_intrinsicallyNecessary v0"
  shows "(v_strictEternity v_x \<longrightarrow> v_independent v_x \<and> v_intrinsicallyNecessary v_x) \<and>
      (v_strictEternity v_y \<longrightarrow> v_independent v_y)"
  using assms by blast+

lemma dm_50_3_eternity_and_necessary_duration_with_reduced_premises:
  assumes h_conditions_of_eternity: "(v_strictEternity v_x \<longrightarrow> v_independent v_x \<and>
      v_intrinsicallyNecessary v_x) \<and> (v_strictEternity v_y \<longrightarrow> v_independent v_y)"
    and h_immutability: "v_intrinsicallyNecessary v_x \<and> v_independent v_x \<longrightarrow>
      v_cannotChangeUnderAnyPower v_x"
    and h_dependent_creature: "v_naturallyIndestructibleCreature v_y \<longrightarrow> \<not> v_independent v_y"
  shows "(v_strictEternity v_x \<longrightarrow> v_cannotChangeUnderAnyPower v_x) \<and>
      (v_naturallyIndestructibleCreature v_y \<longrightarrow> \<not> v_strictEternity v_y)"
  using assms by blast

end

text \<open>DM 50.6. The original declaration is @{thm [source] AccidentsL.dm_50_6_aevum_and_natural_incorruptibility}.\<close>
context
  fixes v_stableDurationOfIncorruptibleCreature :: "'s0 \<Rightarrow> bool"
    and v_stableCreatedExistence :: "'s0 \<Rightarrow> bool"
    and v_naturallyIncorruptible :: "'s0 \<Rightarrow> bool"
    and v_naturallyCorruptible :: "'s0 \<Rightarrow> bool"
    and v_naturallyIndestructibleFeature :: "'s0 \<Rightarrow> bool"
    and v_x :: "'s0"
    and v_y :: "'s0"
begin

private lemma dm_50_6_aevum_and_natural_incorruptibility_canonical_check:
  assumes h_permanence_criterion: "\<forall>v0::'s0. v_stableDurationOfIncorruptibleCreature v0
      \<longleftrightarrow> v_stableCreatedExistence v0 \<and> v_naturallyIncorruptible v0"
    and h_natural_corruptibility: "v_naturallyCorruptible v_x \<longrightarrow> \<not> v_naturallyIncorruptible
      v_x"
    and h_incorruptible_feature: "v_naturallyIndestructibleFeature v_y \<longrightarrow>
      v_stableCreatedExistence v_y \<and> v_naturallyIncorruptible v_y"
  shows "(v_naturallyCorruptible v_x \<longrightarrow> \<not> v_stableDurationOfIncorruptibleCreature v_x)
      \<and> (v_naturallyIndestructibleFeature v_y \<longrightarrow> v_stableDurationOfIncorruptibleCreature
      v_y)"
  by (insert assms; rule AccidentsL.dm_50_6_aevum_and_natural_incorruptibility; assumption)

lemma dm_50_6_aevum_and_natural_incorruptibility_premise_reduction:
  assumes h_permanence_criterion: "\<forall>v0::'s0. v_stableDurationOfIncorruptibleCreature v0
      \<longleftrightarrow> v_stableCreatedExistence v0 \<and> v_naturallyIncorruptible v0"
  shows "(v_stableDurationOfIncorruptibleCreature v_x \<longrightarrow> v_naturallyIncorruptible v_x) \<and>
      (v_stableCreatedExistence v_y \<and> v_naturallyIncorruptible v_y \<longrightarrow>
      v_stableDurationOfIncorruptibleCreature v_y)"
  using assms by blast+

lemma dm_50_6_aevum_and_natural_incorruptibility_with_reduced_premises:
  assumes h_permanence_criterion: "(v_stableDurationOfIncorruptibleCreature v_x \<longrightarrow>
      v_naturallyIncorruptible v_x) \<and> (v_stableCreatedExistence v_y \<and> v_naturallyIncorruptible v_y
      \<longrightarrow> v_stableDurationOfIncorruptibleCreature v_y)"
    and h_natural_corruptibility: "v_naturallyCorruptible v_x \<longrightarrow> \<not> v_naturallyIncorruptible
      v_x"
    and h_incorruptible_feature: "v_naturallyIndestructibleFeature v_y \<longrightarrow>
      v_stableCreatedExistence v_y \<and> v_naturallyIncorruptible v_y"
  shows "(v_naturallyCorruptible v_x \<longrightarrow> \<not> v_stableDurationOfIncorruptibleCreature v_x)
      \<and> (v_naturallyIndestructibleFeature v_y \<longrightarrow> v_stableDurationOfIncorruptibleCreature
      v_y)"
  using assms by blast

end

text \<open>DM 50.10. The original declaration is @{thm [source] AccidentsL.dm_50_10_a_common_clock}.\<close>
context
  fixes v_intrinsicMotion :: "'s0 \<Rightarrow> bool"
    and v_hasOwnDuration :: "'s0 \<Rightarrow> bool"
    and v_commonStandard :: "'s0 \<Rightarrow> bool"
    and v_suitableAsClock :: "'s0 \<Rightarrow> bool"
    and v_adopted :: "'s0 \<Rightarrow> bool"
    and v_m :: "'s0"
    and v_sky :: "'s0"
begin

private lemma dm_50_10_a_common_clock_canonical_check:
  assumes h_duration_of_change: "v_intrinsicMotion v_m \<longrightarrow> v_hasOwnDuration v_m"
    and h_standard_criterion: "\<forall>v0::'s0. v_commonStandard v0 \<longleftrightarrow> v_suitableAsClock v0
      \<and> v_adopted v0"
    and h_standard_adopted: "v_suitableAsClock v_sky \<and> v_adopted v_sky"
  shows "v_commonStandard v_sky \<and> (v_intrinsicMotion v_m \<and> \<not> v_adopted v_m \<longrightarrow>
      v_hasOwnDuration v_m \<and> \<not> v_commonStandard v_m)"
  by (insert assms; rule AccidentsL.dm_50_10_a_common_clock; assumption)

lemma dm_50_10_a_common_clock_premise_reduction:
  assumes h_standard_criterion: "\<forall>v0::'s0. v_commonStandard v0 \<longleftrightarrow> v_suitableAsClock
      v0 \<and> v_adopted v0"
  shows "(v_suitableAsClock v_sky \<and> v_adopted v_sky \<longrightarrow> v_commonStandard v_sky) \<and>
      (v_commonStandard v_m \<longrightarrow> v_adopted v_m)"
  using assms by blast+

lemma dm_50_10_a_common_clock_with_reduced_premises:
  assumes h_duration_of_change: "v_intrinsicMotion v_m \<longrightarrow> v_hasOwnDuration v_m"
    and h_standard_criterion: "(v_suitableAsClock v_sky \<and> v_adopted v_sky \<longrightarrow>
      v_commonStandard v_sky) \<and> (v_commonStandard v_m \<longrightarrow> v_adopted v_m)"
    and h_standard_adopted: "v_suitableAsClock v_sky \<and> v_adopted v_sky"
  shows "v_commonStandard v_sky \<and> (v_intrinsicMotion v_m \<and> \<not> v_adopted v_m \<longrightarrow>
      v_hasOwnDuration v_m \<and> \<not> v_commonStandard v_m)"
  using assms by blast

end

text \<open>DM 54.1. The original declaration is @{thm [source] AccidentsLIV.dm_54_1_objective_being_only}.\<close>
context
  fixes v_merelyIntentionalUnderDescription :: "'s0 \<Rightarrow> bool"
    and v_representedAsAnEntity :: "'s0 \<Rightarrow> bool"
    and v_realizableUnderDescription :: "'s0 \<Rightarrow> bool"
    and v_fallUnderOneIntrinsicConcept :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_y :: "'s0"
    and v_x :: "'s0"
begin

private lemma dm_54_1_objective_being_only_canonical_check:
  assumes h_merely_intentional_criterion: "\<forall>v0::'s0. v_merelyIntentionalUnderDescription v0
      \<longleftrightarrow> v_representedAsAnEntity v0 \<and> \<not> v_realizableUnderDescription v0"
    and h_possible_object: "v_representedAsAnEntity v_y \<and> v_realizableUnderDescription v_y"
    and h_common_concept_test: "v_fallUnderOneIntrinsicConcept v_x v_y \<longrightarrow>
      v_realizableUnderDescription v_y \<longrightarrow> v_realizableUnderDescription v_x"
  shows "\<not> v_merelyIntentionalUnderDescription v_y \<and> (v_merelyIntentionalUnderDescription v_x
      \<longrightarrow> \<not> v_fallUnderOneIntrinsicConcept v_x v_y)"
  by (insert assms; rule AccidentsLIV.dm_54_1_objective_being_only; assumption)

lemma dm_54_1_objective_being_only_premise_reduction:
  assumes h_merely_intentional_criterion: "\<forall>v0::'s0. v_merelyIntentionalUnderDescription v0
      \<longleftrightarrow> v_representedAsAnEntity v0 \<and> \<not> v_realizableUnderDescription v0"
    and h_possible_object: "v_representedAsAnEntity v_y \<and> v_realizableUnderDescription v_y"
  shows "(v_merelyIntentionalUnderDescription v_y \<longrightarrow> \<not> v_realizableUnderDescription v_y)
      \<and> (v_merelyIntentionalUnderDescription v_x \<longrightarrow> \<not> v_realizableUnderDescription
      v_x)"
  and "v_realizableUnderDescription v_y"
  using assms by blast+

lemma dm_54_1_objective_being_only_with_reduced_premises:
  assumes h_merely_intentional_criterion: "(v_merelyIntentionalUnderDescription v_y \<longrightarrow> \<not>
      v_realizableUnderDescription v_y) \<and> (v_merelyIntentionalUnderDescription v_x \<longrightarrow> \<not>
      v_realizableUnderDescription v_x)"
    and h_possible_object: "v_realizableUnderDescription v_y"
    and h_common_concept_test: "v_fallUnderOneIntrinsicConcept v_x v_y \<longrightarrow>
      v_realizableUnderDescription v_y \<longrightarrow> v_realizableUnderDescription v_x"
  shows "\<not> v_merelyIntentionalUnderDescription v_y \<and> (v_merelyIntentionalUnderDescription v_x
      \<longrightarrow> \<not> v_fallUnderOneIntrinsicConcept v_x v_y)"
  using assms by blast

end

text \<open>DM 54.2. The original declaration is @{thm [source] AccidentsLIV.dm_54_2_intentional_production}.\<close>
context
  fixes v_realizableUnderDescription :: "'s1 \<Rightarrow> bool"
    and v_constructsMerelyIntentionalContent :: "'s0 \<Rightarrow> 's1 \<Rightarrow> bool"
    and v_representsAsAnEntity :: "'s0 \<Rightarrow> 's1 \<Rightarrow> bool"
    and v_isKnownBy :: "'s1 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_knowsCreatureImagines :: "'s0 \<Rightarrow> 's1 \<Rightarrow> bool"
    and v_combinesIncompatibleImages :: "'s0 \<Rightarrow> 's1 \<Rightarrow> bool"
    and v_picturedAsOne :: "'s0 \<Rightarrow> 's1 \<Rightarrow> bool"
    and v_imaginaryFiction :: "'s0 \<Rightarrow> 's1 \<Rightarrow> bool"
    and v_y :: "'s1"
    and v_i :: "'s0"
    and v_g :: "'s0"
    and v_x :: "'s1"
    and v_imagined :: "'s1"
begin

private lemma dm_54_2_intentional_production_canonical_check:
  assumes h_formation_criterion: "\<forall>v0::'s0. \<forall>v1::'s1. v_constructsMerelyIntentionalContent v0 v1
      \<longleftrightarrow> v_representsAsAnEntity v0 v1 \<and> \<not> v_realizableUnderDescription v1"
    and h_cognition_of_real_content: "v_isKnownBy v_y v_i \<and> v_realizableUnderDescription v_y"
    and h_knowledge_without_fabrication: "v_knowsCreatureImagines v_g v_x \<and> \<not> v_representsAsAnEntity
      v_g v_x"
    and h_incompatible_images: "v_combinesIncompatibleImages v_i v_imagined \<longrightarrow> v_picturedAsOne
      v_i v_imagined \<and> \<not> v_realizableUnderDescription v_imagined"
    and h_imagined_unity: "v_picturedAsOne v_i v_imagined \<and> \<not> v_realizableUnderDescription v_imagined
      \<longrightarrow> v_imaginaryFiction v_i v_imagined"
  shows "((v_isKnownBy v_y v_i \<and> \<not> v_constructsMerelyIntentionalContent v_i v_y) \<and>
      v_knowsCreatureImagines v_g v_x \<and> \<not> v_constructsMerelyIntentionalContent v_g v_x) \<and>
      (v_combinesIncompatibleImages v_i v_imagined \<longrightarrow> v_imaginaryFiction v_i v_imagined)"
  by (insert assms; rule AccidentsLIV.dm_54_2_intentional_production; assumption)

lemma dm_54_2_intentional_production_premise_reduction:
  assumes h_formation_criterion: "\<forall>v0::'s0. \<forall>v1::'s1. v_constructsMerelyIntentionalContent v0 v1
      \<longleftrightarrow> v_representsAsAnEntity v0 v1 \<and> \<not> v_realizableUnderDescription v1"
  shows "(v_constructsMerelyIntentionalContent v_i v_y \<longrightarrow> \<not> v_realizableUnderDescription
      v_y) \<and> (v_constructsMerelyIntentionalContent v_g v_x \<longrightarrow> v_representsAsAnEntity v_g
      v_x)"
  using assms by blast+

lemma dm_54_2_intentional_production_with_reduced_premises:
  assumes h_formation_criterion: "(v_constructsMerelyIntentionalContent v_i v_y \<longrightarrow> \<not>
      v_realizableUnderDescription v_y) \<and> (v_constructsMerelyIntentionalContent v_g v_x \<longrightarrow>
      v_representsAsAnEntity v_g v_x)"
    and h_cognition_of_real_content: "v_isKnownBy v_y v_i \<and> v_realizableUnderDescription v_y"
    and h_knowledge_without_fabrication: "v_knowsCreatureImagines v_g v_x \<and> \<not> v_representsAsAnEntity
      v_g v_x"
    and h_incompatible_images: "v_combinesIncompatibleImages v_i v_imagined \<longrightarrow> v_picturedAsOne
      v_i v_imagined \<and> \<not> v_realizableUnderDescription v_imagined"
    and h_imagined_unity: "v_picturedAsOne v_i v_imagined \<and> \<not> v_realizableUnderDescription v_imagined
      \<longrightarrow> v_imaginaryFiction v_i v_imagined"
  shows "((v_isKnownBy v_y v_i \<and> \<not> v_constructsMerelyIntentionalContent v_i v_y) \<and>
      v_knowsCreatureImagines v_g v_x \<and> \<not> v_constructsMerelyIntentionalContent v_g v_x) \<and>
      (v_combinesIncompatibleImages v_i v_imagined \<longrightarrow> v_imaginaryFiction v_i v_imagined)"
  using assms by blast

end

text \<open>DM 54.5. The original declaration is @{thm [source] AccidentsLIV.dm_54_5_privation_requires_aptitude}.\<close>
context
  fixes v_isPrivativelyDeprivedOf :: "'s0 \<Rightarrow> 's1 \<Rightarrow> bool"
    and v_lacks :: "'s0 \<Rightarrow> 's1 \<Rightarrow> bool"
    and v_naturallyCapableOf :: "'s0 \<Rightarrow> 's1 \<Rightarrow> bool"
    and v_stone :: "'s0"
    and v_sight :: "'s1"
    and v_animal :: "'s0"
begin

private lemma dm_54_5_privation_requires_aptitude_canonical_check:
  assumes h_privation_criterion: "\<forall>v0::'s0. \<forall>v1::'s1. v_isPrivativelyDeprivedOf v0 v1
      \<longleftrightarrow> v_lacks v0 v1 \<and> v_naturallyCapableOf v0 v1"
    and h_stone_lacks_capacity: "v_lacks v_stone v_sight \<and> \<not> v_naturallyCapableOf v_stone v_sight"
    and h_animal_has_capacity: "v_lacks v_animal v_sight \<and> v_naturallyCapableOf v_animal v_sight"
  shows "v_isPrivativelyDeprivedOf v_animal v_sight \<and> \<not> v_isPrivativelyDeprivedOf v_stone v_sight"
  by (insert assms; rule AccidentsLIV.dm_54_5_privation_requires_aptitude; assumption)

lemma dm_54_5_privation_requires_aptitude_premise_reduction:
  assumes h_privation_criterion: "\<forall>v0::'s0. \<forall>v1::'s1. v_isPrivativelyDeprivedOf v0 v1
      \<longleftrightarrow> v_lacks v0 v1 \<and> v_naturallyCapableOf v0 v1"
    and h_stone_lacks_capacity: "v_lacks v_stone v_sight \<and> \<not> v_naturallyCapableOf v_stone v_sight"
  shows "(v_lacks v_animal v_sight \<and> v_naturallyCapableOf v_animal v_sight \<longrightarrow>
      v_isPrivativelyDeprivedOf v_animal v_sight) \<and> (v_isPrivativelyDeprivedOf v_stone v_sight
      \<longrightarrow> v_naturallyCapableOf v_stone v_sight)"
  and "\<not> v_naturallyCapableOf v_stone v_sight"
  using assms by blast+

lemma dm_54_5_privation_requires_aptitude_with_reduced_premises:
  assumes h_privation_criterion: "(v_lacks v_animal v_sight \<and> v_naturallyCapableOf v_animal v_sight
      \<longrightarrow> v_isPrivativelyDeprivedOf v_animal v_sight) \<and> (v_isPrivativelyDeprivedOf v_stone
      v_sight \<longrightarrow> v_naturallyCapableOf v_stone v_sight)"
    and h_stone_lacks_capacity: "\<not> v_naturallyCapableOf v_stone v_sight"
    and h_animal_has_capacity: "v_lacks v_animal v_sight \<and> v_naturallyCapableOf v_animal v_sight"
  shows "v_isPrivativelyDeprivedOf v_animal v_sight \<and> \<not> v_isPrivativelyDeprivedOf v_stone v_sight"
  using assms by blast

end

text \<open>DM 54.6. The original declaration is @{thm [source] AccidentsLIV.dm_54_6_defects_of_real_reference}.\<close>
context
  fixes v_counterpartExists :: "'s0 \<Rightarrow> bool"
    and v_objectiveRelation :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_distinctInReality :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_hasSufficientGround :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_merelyIntentionalRelation :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_representedRelation :: "'s0 \<Rightarrow> 's0 \<Rightarrow> bool"
    and v_f :: "'s0"
    and v_t :: "'s0"
begin

private lemma dm_54_6_defects_of_real_reference_canonical_check:
  assumes h_real_relation_conditions: "v_objectiveRelation v_f v_t \<longrightarrow> v_counterpartExists v_t
      \<and> v_distinctInReality v_f v_t \<and> v_hasSufficientGround v_f v_t"
    and h_intentional_relation_criterion: "v_merelyIntentionalRelation v_f v_t \<longleftrightarrow>
      v_representedRelation v_f v_t \<and> \<not> v_objectiveRelation v_f v_t"
    and h_failure_of_real_ground: "v_representedRelation v_f v_t \<and> (\<not> v_counterpartExists v_t \<or>
      \<not> v_distinctInReality v_f v_t \<or> \<not> v_hasSufficientGround v_f v_t)"
  shows "v_merelyIntentionalRelation v_f v_t"
  by (insert assms; rule AccidentsLIV.dm_54_6_defects_of_real_reference; assumption)

lemma dm_54_6_defects_of_real_reference_premise_reduction:
  assumes h_intentional_relation_criterion: "v_merelyIntentionalRelation v_f v_t \<longleftrightarrow>
      v_representedRelation v_f v_t \<and> \<not> v_objectiveRelation v_f v_t"
  shows "v_representedRelation v_f v_t \<and> \<not> v_objectiveRelation v_f v_t \<longrightarrow>
      v_merelyIntentionalRelation v_f v_t"
  using assms by blast+

lemma dm_54_6_defects_of_real_reference_with_reduced_premises:
  assumes h_real_relation_conditions: "v_objectiveRelation v_f v_t \<longrightarrow> v_counterpartExists v_t
      \<and> v_distinctInReality v_f v_t \<and> v_hasSufficientGround v_f v_t"
    and h_intentional_relation_criterion: "v_representedRelation v_f v_t \<and> \<not> v_objectiveRelation v_f
      v_t \<longrightarrow> v_merelyIntentionalRelation v_f v_t"
    and h_failure_of_real_ground: "v_representedRelation v_f v_t \<and> (\<not> v_counterpartExists v_t \<or>
      \<not> v_distinctInReality v_f v_t \<or> \<not> v_hasSufficientGround v_f v_t)"
  shows "v_merelyIntentionalRelation v_f v_t"
  using assms by blast

lemma dm_54_6_defects_of_real_reference_recovers_intentional_relation_criterion:
  assumes h_real_relation_conditions: "v_objectiveRelation v_f v_t \<longrightarrow> v_counterpartExists v_t
      \<and> v_distinctInReality v_f v_t \<and> v_hasSufficientGround v_f v_t"
    and h_intentional_relation_criterion: "v_representedRelation v_f v_t \<and> \<not> v_objectiveRelation v_f
      v_t \<longrightarrow> v_merelyIntentionalRelation v_f v_t"
    and h_failure_of_real_ground: "v_representedRelation v_f v_t \<and> (\<not> v_counterpartExists v_t \<or>
      \<not> v_distinctInReality v_f v_t \<or> \<not> v_hasSufficientGround v_f v_t)"
  shows "v_merelyIntentionalRelation v_f v_t \<longleftrightarrow> v_representedRelation v_f v_t \<and> \<not>
      v_objectiveRelation v_f v_t"
  using assms by blast

end

end
