theory Aquinas_SupplementRelationAndDefinitionOfMarriage
  imports Aquinas_SupplementDissolutionOfBetrothal
begin

lemma distinction_between_bond_and_relation_follows_from_efficient_causation_but_requires_classifying_the_bond_as_efficient:
  fixes bond union :: "'e"
    and efficientlyCauses :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "efficientlyCauses bond union"
      "(\<forall> x. \<not> efficientlyCauses x x)"
  shows "bond \<noteq> union"
  using assms by blast

lemma the_sensible_sign_argument_excludes_a_relational_constituent_only_if_every_sacramental_constituent_is_itself_sensible:
  fixes marriage :: "'e"
    and constituent sensible relation :: "'e \<Rightarrow> bool"
  assumes "constituent marriage"
      "(\<forall> x. constituent x \<longrightarrow> sensible x)"
      "(\<forall> x. relation x \<longrightarrow> \<not> sensible x)"
  shows "\<not> relation marriage"
  using assms by blast

lemma two_distinct_subjects_yield_distinct_inhering_relations_when_the_bearer_can_be_recovered_from_each_relation:
  fixes first second :: "'e"
    and relationIn :: "'e \<Rightarrow> 'f"
    and bearer :: "'f \<Rightarrow> 'e"
  assumes "first \<noteq> second"
      "(\<forall> x. bearer (relationIn x) = x)"
  shows "relationIn first \<noteq> relationIn second"
  using assms by metis

lemma reciprocal_spousal_predications_supply_the_two_terms_of_a_relation:
  fixes first second :: "'e"
    and husbandOf wifeOf :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and reciprocallyDescribed :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "husbandOf first second \<and> wifeOf second first"
      "(\<forall> x y. husbandOf x y \<longrightarrow> wifeOf y x \<longrightarrow> reciprocallyDescribed x y)"
  shows "reciprocallyDescribed first second"
  using assms by blast

lemma a_scripturally_asserted_union_toward_one_thing_suffices_for_the_article_to_predicate_conjunction:
  fixes first second :: "'e"
    and oneFlesh :: "'f"
    and joinedIn :: "'e \<Rightarrow> 'e \<Rightarrow> 'f \<Rightarrow> bool"
    and conjoined :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "joinedIn first second oneFlesh"
      "(\<forall> x y. ((\<exists> t. joinedIn x y t)) \<longrightarrow> conjoined x y)"
  shows "conjoined first second"
  using assms by blast

lemma identity_of_a_formal_bond_with_the_union_is_compatible_with_a_distinct_efficient_act:
  fixes bond union consentAct :: "'e"
    and produces :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "bond = union"
      "produces consentAct union"
      "(\<forall> x. \<not> produces x x)"
  shows "bond = union \<and> consentAct \<noteq> bond"
  using assms by metis

lemma sensible_consent_can_cause_the_relation_without_making_that_relation_a_sensible_accident:
  fixes words relation :: "'e"
    and sensible :: "'e \<Rightarrow> bool"
    and produces :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "sensible words"
      "produces words relation"
      "\<not> sensible relation"
  shows "((\<exists> x. sensible x \<and> produces x relation)) \<and> \<not> sensible relation"
  using assms by blast

lemma one_numerical_end_has_two_distinct_subject_borne_relations_when_the_two_bearers_differ:
  assumes "first \<noteq> second"
  shows "(first, shared) \<noteq> (second, shared) \<and> snd (first, shared) = snd (second, shared)"
  using assms by simp

lemma paternal_naming_would_follow_from_the_objects_alleged_ranking_only_if_names_always_followed_that_ranking:
  fixes father mother :: "'e"
    and dignity :: "'e \<Rightarrow> nat"
    and preferredNameFrom :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "dignity mother < dignity father"
      "(\<forall> x y. dignity y < dignity x \<longrightarrow> preferredNameFrom x y)"
  shows "preferredNameFrom father mother"
  using assms by blast

lemma an_incidental_ceremony_cannot_name_marriage_if_every_name_must_name_an_essential_constituent:
  fixes veiling :: "'e"
    and essential appropriateNameSource :: "'e \<Rightarrow> bool"
  assumes "\<not> essential veiling"
      "(\<forall> x. appropriateNameSource x \<longrightarrow> essential x)"
  shows "\<not> appropriateNameSource veiling"
  using assms by blast

lemma a_generic_feature_cannot_supply_a_proper_name_under_an_unqualified_rule_against_generic_names:
  fixes conjunction :: "'e"
    and genericFeature supportsProperName :: "'e \<Rightarrow> bool"
  assumes "genericFeature conjunction"
      "(\<forall> x. genericFeature x \<longrightarrow> \<not> supportsProperName x)"
  shows "\<not> supportsProperName conjunction"
  using assms by blast

lemma ordinary_linguistic_usage_supplies_evidence_for_the_three_attested_names:
  fixes coniugium nuptiae matrimonium :: "'e"
    and inUse admissible :: "'e \<Rightarrow> bool"
  assumes "inUse coniugium \<and> inUse nuptiae \<and> inUse matrimonium"
      "(\<forall> word. inUse word \<longrightarrow> admissible word)"
  shows "admissible coniugium \<and> admissible nuptiae \<and> admissible matrimonium"
  using assms by blast

datatype marriage_explanation = MarriageEssence | MarriageCause | MarriageEffect
datatype marriage_word = WordConiugium | WordNuptiae | WordMatrimonium
datatype marriage_definition = LombardUnion | HughConsent | SharedLife
fun marriage_word_respect :: "marriage_word \<Rightarrow> marriage_explanation" where
  "marriage_word_respect WordConiugium = MarriageEssence" |
  "marriage_word_respect WordNuptiae = MarriageCause" |
  "marriage_word_respect WordMatrimonium = MarriageEffect"
fun marriage_definition_respect :: "marriage_definition \<Rightarrow> marriage_explanation" where
  "marriage_definition_respect LombardUnion = MarriageEssence" |
  "marriage_definition_respect HughConsent = MarriageCause" |
  "marriage_definition_respect SharedLife = MarriageEffect"
fun definition_with_same_respect :: "marriage_word \<Rightarrow> marriage_definition" where
  "definition_with_same_respect WordConiugium = LombardUnion" |
  "definition_with_same_respect WordNuptiae = HughConsent" |
  "definition_with_same_respect WordMatrimonium = SharedLife"

lemma the_three_ordinary_names_and_the_three_definitional_perspectives_share_an_explicit_cause_essence_effect_scheme:
  "marriage_word_respect word = marriage_definition_respect account \<longleftrightarrow> account = definition_with_same_respect word"
  by (cases word; cases account) simp_all

lemma a_name_tracking_the_authors_assigned_childrearing_role_can_differ_from_a_name_tracking_alleged_rank:
  fixes mother father :: "'e"
    and caregiving attributedRank :: "'e \<Rightarrow> nat"
  assumes "caregiving father < caregiving mother"
      "attributedRank mother < attributedRank father"
  shows "\<not> ((\<forall> x y. caregiving x < caregiving y \<longrightarrow> attributedRank x < attributedRank y))"
  using assms by (meson less_asym)

lemma an_incidental_feature_can_make_an_essence_known_and_thus_provide_a_name:
  fixes ceremony :: "'e"
    and incidental helpsRecognize admissibleSource :: "'e \<Rightarrow> bool"
  assumes "incidental ceremony \<and> helpsRecognize ceremony"
      "(\<forall> x. helpsRecognize x \<longrightarrow> admissibleSource x)"
  shows "(\<exists> x. incidental x \<and> admissibleSource x)"
  using assms by blast

lemma two_different_reasons_can_explain_a_species_retaining_a_name_drawn_from_its_genus:
  fixes accident animal marriage :: "'e"
    and addsNoHigherFeature fullyRealizesGenus canBearGenericName :: "'e \<Rightarrow> bool"
  assumes "addsNoHigherFeature accident \<and> fullyRealizesGenus animal \<and> fullyRealizesGenus marriage"
      "(\<forall> x. addsNoHigherFeature x \<longrightarrow> canBearGenericName x)"
      "(\<forall> x. fullyRealizesGenus x \<longrightarrow> canBearGenericName x)"
  shows "canBearGenericName accident \<and> canBearGenericName animal \<and> canBearGenericName marriage"
  using assms by blast

lemma the_definition_is_circular_if_marital_is_analyzed_by_the_very_marriage_it_is_used_to_define:
  fixes marriage husband :: "'e"
    and needsToDefine :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "needsToDefine husband marriage"
      "needsToDefine marriage husband"
  shows "(\<exists> x y. needsToDefine x y \<and> needsToDefine y x)"
  using assms by blast

lemma reciprocal_status_does_not_select_the_adjective_from_either_party_without_a_further_asymmetry:
  fixes husband wife :: "'e"
    and related :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and basisForNaming :: "'e \<Rightarrow> bool"
  assumes "related husband wife \<and> related wife husband"
      "(\<forall> x y. related x y \<longrightarrow> related y x \<longrightarrow> (basisForNaming x \<longleftrightarrow> basisForNaming y))"
  shows "basisForNaming husband \<longleftrightarrow> basisForNaming wife"
  using assms by blast

lemma difference_in_individual_habits_undermines_a_common_life_definition_only_if_it_requires_identical_habits:
  fixes first second :: "'e"
    and habits :: "'e \<Rightarrow> 'f"
    and indivisibleCommonLife :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "habits first \<noteq> habits second"
      "(\<forall> x y. indivisibleCommonLife x y \<longrightarrow> habits x = habits y)"
  shows "\<not> indivisibleCommonLife first second"
  using assms by blast

lemma distinct_definitions_can_agree_on_the_thing_while_referring_to_different_explanatory_respects:
  fixes hugh commonLife :: "'e"
    and marriage :: "'f"
    and describes :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and looksToCause :: "'e \<Rightarrow> bool"
  assumes "describes hugh marriage \<and> describes commonLife marriage"
      "looksToCause hugh \<and> \<not> looksToCause commonLife"
  shows "((\<exists> x y. describes x marriage \<and> describes y marriage \<and> looksToCause x \<and> \<not> looksToCause y))"
  using assms by blast

lemma lombards_terms_restrict_the_genus_by_the_subject_the_common_end_and_the_endurance_of_the_bond:
  fixes couple :: "'e"
    and maritalEnd :: "'f"
    and legitimate enduring :: "'e \<Rightarrow> bool"
    and orderedToward :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and qualifiesDescribedUnion :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. qualifiesDescribedUnion x \<longleftrightarrow> legitimate x \<and> orderedToward x maritalEnd \<and> enduring x)"
      "legitimate couple \<and> orderedToward couple maritalEnd"
  shows "qualifiesDescribedUnion couple \<longleftrightarrow> enduring couple"
  using assms by blast

lemma an_independent_account_of_the_office_allows_the_marital_adjective_to_be_expanded_without_using_the_word_being_defined:
  fixes people :: "'e"
    and office :: "'f"
    and orderedTo :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and maritalAdjective satisfiesOffice :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. maritalAdjective x \<longleftrightarrow> orderedTo x office)"
      "(\<forall> x. orderedTo x office \<longleftrightarrow> satisfiesOffice x)"
  shows "maritalAdjective people \<longleftrightarrow> satisfiesOffice people"
  using assms by blast

lemma the_preference_for_a_gendered_adjective_depends_on_the_authors_interpretation_of_the_end:
  fixes husband wife :: "'e"
    and specifiedFrom :: "'e \<Rightarrow> bool"
    and orderedFor :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "orderedFor wife husband"
      "(\<forall> x y. orderedFor x y \<longrightarrow> specifiedFrom y)"
  shows "specifiedFrom husband"
  using assms by blast

lemma a_shared_domestic_life_can_include_different_individual_actions:
  fixes first second :: "'e"
    and sharedHousehold :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and action :: "'e \<Rightarrow> 'f"
  assumes "sharedHousehold first second"
      "action first \<noteq> action second"
  shows "\<not> ((\<forall> x y. sharedHousehold x y \<longrightarrow> action x = action y))"
  using assms by blast

lemma the_definition_by_hugh_picks_out_cause_and_that_by_lombard_picks_out_essence:
  "marriage_definition_respect HughConsent = MarriageCause \<and> marriage_definition_respect LombardUnion = MarriageEssence \<and> marriage_definition_respect SharedLife = MarriageEffect"
  by simp

end
