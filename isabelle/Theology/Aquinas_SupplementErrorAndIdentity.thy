theory Aquinas_SupplementErrorAndIdentity
  imports Aquinas_SupplementClassesOfImpediments
begin

lemma ignorance_and_error_differ_regarding_the_presence_of_a_judgment_even_when_both_impair_a_voluntary_act:
  fixes mereIgnorance erroneousJudgment :: "'e"
    and containsJudgment :: "'e \<Rightarrow> bool"
  assumes "\<not> containsJudgment mereIgnorance"
      "containsJudgment erroneousJudgment"
  shows "mereIgnorance \<noteq> erroneousJudgment"
  using assms by auto

lemma lack_of_direct_opposition_to_the_goods_excludes_error_only_if_no_impediment_can_operate_through_the_cause_of_marriage:
  fixes error :: "'e"
    and directlyOpposesGood impedes :: "'e \<Rightarrow> bool"
  assumes "\<not> directlyOpposesGood error"
      "(\<forall> x. impedes x \<longrightarrow> directlyOpposesGood x)"
  shows "\<not> impedes error"
  using assms by blast

lemma the_baptism_of_a_misidentified_recipient_transfers_to_marriage_only_if_the_agents_intention_has_the_same_causal_role:
  fixes baptism marriage :: "'e"
    and validDespiteWrongIdentity :: "'e \<Rightarrow> bool"
  assumes "validDespiteWrongIdentity baptism"
      "validDespiteWrongIdentity baptism \<longrightarrow> validDespiteWrongIdentity marriage"
  shows "validDespiteWrongIdentity marriage"
  using assms by blast

lemma the_eventual_marriage_of_jacob_and_leah_does_not_locate_the_time_at_which_the_union_became_valid:
  fixes first laterTime :: "'e"
    and mistaken married :: "'e \<Rightarrow> bool"
  assumes "mistaken first"
      "married laterTime"
      "married laterTime \<longrightarrow> married first"
  shows "mistaken first \<and> married first"
  using assms by blast

lemma an_error_opposed_to_consent_prevents_the_bond_that_requires_that_consent:
  fixes agreement :: "'e"
    and relevantError genuineConsent trueMarriage :: "'e \<Rightarrow> bool"
  assumes "relevantError agreement"
      "(\<forall> x. relevantError x \<longrightarrow> \<not> genuineConsent x)"
      "(\<forall> x. trueMarriage x \<longrightarrow> genuineConsent x)"
  shows "\<not> trueMarriage agreement"
  using assms by blast

lemma absence_of_knowledge_of_relevant_particulars_prevents_voluntary_nuptial_consent_under_the_cited_definition:
  fixes choice :: "'e"
    and knowsParticulars voluntary validConsent :: "'e \<Rightarrow> bool"
  assumes "\<not> knowsParticulars choice"
      "(\<forall> x. voluntary x \<longrightarrow> knowsParticulars x)"
      "(\<forall> x. validConsent x \<longrightarrow> voluntary x)"
  shows "\<not> validConsent choice"
  using assms by blast

lemma a_positive_but_misdirected_judgment_can_be_the_proximate_intellectual_defect_in_a_voluntary_undertaking:
  fixes act :: "'e"
    and wills lacksRelevantKnowledge falseEstimate :: "'e \<Rightarrow> bool"
  assumes "wills act"
      "lacksRelevantKnowledge act"
      "(\<forall> x. wills x \<longrightarrow> lacksRelevantKnowledge x \<longrightarrow> falseEstimate x)"
  shows "wills act \<and> falseEstimate act"
  using assms by blast

lemma an_impediment_at_the_level_of_consent_blocks_the_union_without_requiring_direct_opposition_to_its_goods:
  fixes caseAtIssue :: "'e"
    and consent validMarriage goodsContradicted :: "'e \<Rightarrow> bool"
  assumes "\<not> consent caseAtIssue"
      "\<not> goodsContradicted caseAtIssue"
      "(\<forall> x. validMarriage x \<longrightarrow> consent x)"
  shows "\<not> validMarriage caseAtIssue \<and> \<not> goodsContradicted caseAtIssue"
  using assms by blast

lemma a_ministers_directed_application_of_water_and_a_spouses_person_specifying_consent_have_different_immediate_effects:
  fixes baptism marriage :: "'e"
    and worksDespiteNameMistake identityAffectsImmediateCause :: "'e \<Rightarrow> bool"
  assumes "worksDespiteNameMistake baptism \<and> \<not> identityAffectsImmediateCause baptism"
      "identityAffectsImmediateCause marriage"
  shows "((\<exists> x. worksDespiteNameMistake x \<and> \<not> identityAffectsImmediateCause x)) \<and> ((\<exists> x. identityAffectsImmediateCause x))"
  using assms by blast

lemma a_later_consent_can_establish_jacobs_union_with_leah_despite_its_absence_in_the_prior_mistaken_encounter:
  fixes initial subsequent :: "'e"
    and consentsToLeah marriedToLeah :: "'e \<Rightarrow> bool"
  assumes "\<not> consentsToLeah initial \<and> consentsToLeah subsequent"
      "(\<forall> t. marriedToLeah t \<longleftrightarrow> consentsToLeah t)"
  shows "\<not> marriedToLeah initial \<and> marriedToLeah subsequent"
  using assms by blast

lemma universal_invalidation_follows_only_if_error_impedes_by_its_genus_without_an_essential_qualification:
  fixes mistake :: "'e"
    and error invalidates :: "'e \<Rightarrow> bool"
  assumes "error mistake"
      "(\<forall> x. error x \<longrightarrow> invalidates x)"
  shows "invalidates mistake"
  using assms by blast

lemma greater_seriousness_of_a_doctrinal_error_does_not_make_it_a_stronger_impediment_without_a_monotonicity_premise:
  fixes doctrine identity :: "'e"
    and gravity :: "'e \<Rightarrow> nat"
    and impedes :: "'e \<Rightarrow> bool"
  assumes "gravity identity < gravity doctrine"
      "impedes identity"
      "(\<forall> x y. gravity x < gravity y \<longrightarrow> impedes x \<longrightarrow> impedes y)"
  shows "impedes doctrine"
  using assms by blast

lemma mistake_about_any_circumstance_would_invalidate_only_if_every_circumstance_were_required_for_voluntariness_of_the_relevant_choice:
  fixes circumstance :: "'e"
    and unknown invalidatesConsent :: "'e \<Rightarrow> bool"
  assumes "unknown circumstance"
      "(\<forall> c. unknown c \<longrightarrow> invalidatesConsent c)"
  shows "invalidatesConsent circumstance"
  using assms by blast

lemma shared_status_as_a_personal_accident_does_not_by_itself_transfer_the_effect_of_historical_servile_status_to_wealth_or_quality:
  fixes status quality :: "'e"
    and accidental impedesWhenUnknown :: "'e \<Rightarrow> bool"
  assumes "accidental status \<and> accidental quality"
      "impedesWhenUnknown status"
      "(\<forall> x y. accidental x \<longrightarrow> accidental y \<longrightarrow> impedesWhenUnknown x \<longrightarrow> impedesWhenUnknown y)"
  shows "impedesWhenUnknown quality"
  using assms by blast

lemma using_condition_univocally_would_extend_the_servitude_argument_to_nobility_and_honor:
  fixes servitude nobility :: "'e"
    and socialCondition impedesWhenUnknown :: "'e \<Rightarrow> bool"
  assumes "socialCondition servitude \<and> socialCondition nobility"
      "impedesWhenUnknown servitude"
      "(\<forall> x y. socialCondition x \<longrightarrow> socialCondition y \<longrightarrow> impedesWhenUnknown x \<longrightarrow> impedesWhenUnknown y)"
  shows "impedesWhenUnknown nobility"
  using assms by blast

lemma classing_every_unknown_disqualification_as_an_error_impediment_requires_distinguishing_what_actually_does_the_invalidating:
  fixes worship incapacity :: "'e"
    and inherentBar countedAsError :: "'e \<Rightarrow> bool"
  assumes "inherentBar worship \<and> inherentBar incapacity"
      "(\<forall> x. inherentBar x \<longrightarrow> countedAsError x)"
  shows "countedAsError worship \<and> countedAsError incapacity"
  using assms by blast

lemma substitution_of_equivalent_money_is_harmless_only_under_a_valuation_that_uses_money_as_measure:
  fixes coinA coinB :: "'e"
    and worth :: "'e \<Rightarrow> nat"
    and interchangeable :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "worth coinA = worth coinB"
      "(\<forall> x y. worth x = worth y \<longrightarrow> interchangeable x y)"
  shows "interchangeable coinA coinB"
  using assms by blast

lemma years_of_life_together_and_children_establish_the_original_consent_only_if_subsequent_conduct_always_discloses_that_earlier_consent:
  fixes household :: "'e"
    and longLifeAndChildren initialConsent :: "'e \<Rightarrow> bool"
  assumes "longLifeAndChildren household"
      "(\<forall> x. longLifeAndChildren x \<longrightarrow> initialConsent x)"
  shows "initialConsent household"
  using assms by blast

lemma being_unable_to_return_to_the_person_originally_intended_does_not_by_itself_establish_consent_to_the_person_substituted:
  fixes spouse :: "'e"
    and canReturn mustStayWithSubstitute :: "'e \<Rightarrow> bool"
  assumes "\<not> canReturn spouse"
      "canReturn spouse \<or> mustStayWithSubstitute spouse"
  shows "mustStayWithSubstitute spouse"
  using assms by blast

lemma an_error_about_an_essential_feature_is_a_specific_subclass_of_the_errors_relevant_to_this_rule:
  fixes essentialCase accidentCase :: "'e"
    and error concernsEssence :: "'e \<Rightarrow> bool"
  assumes "error essentialCase \<and> concernsEssence essentialCase"
      "error accidentCase \<and> \<not> concernsEssence accidentCase"
  shows "((\<exists> x. error x \<and> concernsEssence x)) \<and> \<not> ((\<forall> x. error x \<longrightarrow> concernsEssence x))"
  using assms by blast

lemma an_erroneous_belief_about_sacramental_effects_can_leave_the_intention_to_do_what_the_church_does_intact:
  fixes person :: "'e"
    and mistakenAboutEffect intendsRite receivesCharacter :: "'e \<Rightarrow> bool"
  assumes "mistakenAboutEffect person"
      "intendsRite person"
      "(\<forall> x. intendsRite x \<longrightarrow> receivesCharacter x)"
  shows "mistakenAboutEffect person \<and> receivesCharacter person"
  using assms by blast

lemma an_incidental_error_compatible_with_the_relevant_voluntary_choice_refutes_the_rule_that_all_circumstantial_ignorance_excuses_completely:
  fixes caseAtIssue :: "'e"
    and mistakenCircumstance whollyInvoluntary :: "'e \<Rightarrow> bool"
  assumes "mistakenCircumstance caseAtIssue \<and> \<not> whollyInvoluntary caseAtIssue"
  shows "\<not> ((\<forall> x. mistakenCircumstance x \<longrightarrow> whollyInvoluntary x))"
  using assms by blast

lemma wealth_and_quality_can_vary_without_changing_the_constitutive_power_at_issue_in_the_historical_status_case:
  fixes wealth quality servileCondition :: "'e"
    and changesAvailablePower :: "'e \<Rightarrow> bool"
  assumes "\<not> changesAvailablePower wealth \<and> \<not> changesAvailablePower quality"
      "changesAvailablePower servileCondition"
  shows "((\<exists> x. changesAvailablePower x)) \<and> (\<not> changesAvailablePower wealth \<and> \<not> changesAvailablePower quality)"
  using assms by blast

datatype 'p how_partner_is_selected = NamedIndividual 'p | HolderOfDescription
fun person_intended :: "'p \<Rightarrow> 'p how_partner_is_selected \<Rightarrow> 'p" where
  "person_intended actualHolder (NamedIndividual person) = person" |
  "person_intended actualHolder HolderOfDescription = actualHolder"

lemma an_erroneous_attribution_of_rank_changes_the_intended_partner_only_when_the_description_selects_the_person:
  assumes "presented \<noteq> kingsSon"
  shows "person_intended kingsSon (NamedIndividual presented) = presented \<and>
    person_intended kingsSon HolderOfDescription \<noteq> presented"
  using assms by simp

lemma knowledge_can_remove_an_error_based_impediment_while_leaving_an_independent_ineligibility_operative:
  fixes servileCondition orders :: "'e"
    and barredWhenKnown barredWhenUnknown :: "'e \<Rightarrow> bool"
  assumes "\<not> barredWhenKnown servileCondition \<and> barredWhenUnknown servileCondition"
      "barredWhenKnown orders \<and> barredWhenUnknown orders"
  shows "((\<exists> x. barredWhenUnknown x \<and> \<not> barredWhenKnown x)) \<and> ((\<exists> x. barredWhenUnknown x \<and> barredWhenKnown x))"
  using assms by blast

lemma equal_means_of_payment_and_different_objects_sought_for_themselves_support_different_contractual_tests:
  fixes firstCoin secondCoin horse donkey :: "'e"
    and worth :: "'e \<Rightarrow> nat"
    and intendedKind :: "'e \<Rightarrow> 'f"
  assumes "worth firstCoin = worth secondCoin"
      "intendedKind horse \<noteq> intendedKind donkey"
  shows "((\<exists> x y. worth x = worth y)) \<and> ((\<exists> x y. intendedKind x \<noteq> intendedKind y))"
  using assms by blast

lemma passage_of_time_without_fresh_consent_cannot_cure_the_original_error_of_person_under_the_stated_rule:
  fixes household :: "'e"
    and longCohabitation freshConsent validAfterError :: "'e \<Rightarrow> bool"
  assumes "longCohabitation household"
      "\<not> freshConsent household"
      "(\<forall> x. validAfterError x \<longrightarrow> freshConsent x)"
  shows "longCohabitation household \<and> \<not> validAfterError household"
  using assms by blast

lemma a_substituted_person_cannot_become_a_second_spouse_while_a_prior_genuine_marriage_still_exists:
  fixes first second :: "'e"
    and spouse :: "'e \<Rightarrow> bool"
  assumes "first \<noteq> second"
      "spouse first"
      "(\<forall> x y. spouse x \<longrightarrow> spouse y \<longrightarrow> x = y)"
  shows "\<not> spouse second"
  using assms by blast

end
