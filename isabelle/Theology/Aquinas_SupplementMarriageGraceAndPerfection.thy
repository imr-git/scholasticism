theory Aquinas_SupplementMarriageGraceAndPerfection
  imports Aquinas_SupplementMarriageSignAndInstitution
begin

lemma lack_of_an_essential_nuptial_consecration_would_exclude_grace_if_only_such_a_consecration_sanctified:
  fixes marriage :: "'e"
    and hasEssentialConsecration confersGrace :: "'e \<Rightarrow> bool"
  assumes "\<not> hasEssentialConsecration marriage"
      "(\<forall> x. confersGrace x \<longrightarrow> hasEssentialConsecration x)"
  shows "\<not> confersGrace marriage"
  using assms by blast

lemma two_denials_of_immediate_grace_causation_exclude_grace_only_if_every_possible_cause_is_one_of_those_immediate_causes:
  fixes act words :: "'e"
    and directlyCausesGrace :: "'e \<Rightarrow> bool"
    and graceGiven :: "bool"
  assumes "\<not> directlyCausesGrace act"
      "\<not> directlyCausesGrace words"
      "graceGiven \<longrightarrow> directlyCausesGrace act \<or> directlyCausesGrace words"
  shows "\<not> graceGiven"
  using assms by blast

lemma a_common_wound_would_require_everyone_to_marry_if_marriage_were_the_sole_adequate_remedy:
  fixes wounded mustMarry :: "'e \<Rightarrow> bool"
    and marriageTreatsWound :: "bool"
  assumes "(\<forall> x. wounded x)"
      "marriageTreatsWound"
      "(\<forall> x. marriageTreatsWound \<longrightarrow> wounded x \<longrightarrow> mustMarry x)"
  shows "(\<forall> x. mustMarry x)"
  using assms by blast

lemma the_intensification_argument_excludes_a_remedy_only_if_the_same_act_intensifies_the_same_wound_in_the_same_respect:
  fixes act :: "'e"
    and exercisesDesire intensifiesWound offersRemedy :: "'e \<Rightarrow> bool"
  assumes "exercisesDesire act"
      "(\<forall> x. exercisesDesire x \<longrightarrow> intensifiesWound x)"
      "(\<forall> x. intensifiesWound x \<longrightarrow> \<not> offersRemedy x)"
  shows "\<not> offersRemedy act"
  using assms by blast

lemma applying_the_converse_of_the_definition_yields_grace_causality_for_marriage:
  fixes marriage :: "'e"
    and sacrament sensibleSign causesGrace :: "'e \<Rightarrow> bool"
  assumes "sacrament marriage"
      "(\<forall> x. sacrament x \<longleftrightarrow> sensibleSign x \<and> causesGrace x)"
  shows "causesGrace marriage"
  using assms by blast

lemma augustines_remedial_description_requires_grace_given_the_stated_means_of_restraining_desire:
  fixes marriage :: "'e"
    and remedy restrains givesGrace :: "'e \<Rightarrow> bool"
  assumes "remedy marriage"
      "(\<forall> x. remedy x \<longrightarrow> restrains x)"
      "(\<forall> x. restrains x \<longrightarrow> givesGrace x)"
  shows "givesGrace marriage"
  using assms by blast

datatype marriage_grace_view = MarriageSignsOnly | MarriageRestrainsOnly | MarriageAssistsOffice
fun grace_restrains_in_marriage :: "marriage_grace_view \<Rightarrow> bool" where
  "grace_restrains_in_marriage MarriageSignsOnly = False" |
  "grace_restrains_in_marriage MarriageRestrainsOnly = True" |
  "grace_restrains_in_marriage MarriageAssistsOffice = True"
fun grace_assists_marriage_office :: "marriage_grace_view \<Rightarrow> bool" where
  "grace_assists_marriage_office MarriageSignsOnly = False" |
  "grace_assists_marriage_office MarriageRestrainsOnly = False" |
  "grace_assists_marriage_office MarriageAssistsOffice = True"

lemma only_the_third_reported_view_combines_restraint_by_grace_with_positive_aid_for_the_marital_office:
  "((grace_restrains_in_marriage view \<and> grace_assists_marriage_office view) \<longleftrightarrow> view = MarriageAssistsOffice) \<and>
   ((grace_restrains_in_marriage view \<longrightarrow> grace_assists_marriage_office view) \<longleftrightarrow> view \<noteq> MarriageRestrainsOnly)"
  by (cases view) simp_all

lemma a_divinely_provided_aid_must_include_grace_when_the_office_requires_it_for_fitting_exercise:
  fixes marriageOffice :: "'e"
    and entrusted :: "'e \<Rightarrow> bool"
    and supplied fits :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and includesGrace :: "'f \<Rightarrow> bool"
  assumes "entrusted marriageOffice"
      "(\<forall> x. entrusted x \<longrightarrow> (\<exists> help. supplied x help \<and> fits x help))"
      "(\<forall> h. fits marriageOffice h \<longrightarrow> includesGrace h)"
  shows "(\<exists> help. supplied marriageOffice help \<and> includesGrace help)"
  using assms by blast

lemma the_comparison_with_baptism_allows_sanctification_to_depend_on_christ_without_a_priestly_consecration:
  fixes baptism marriage :: "'e"
    and bodilyContact passion :: "'f"
    and derivesFrom :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and priestlyConsecrationEssential :: "'e \<Rightarrow> bool"
  assumes "derivesFrom baptism bodilyContact"
      "derivesFrom marriage passion"
      "\<not> priestlyConsecrationEssential marriage"
  shows "((\<exists> x y. derivesFrom x y)) \<and> ((\<exists> r. derivesFrom marriage r \<and> \<not> priestlyConsecrationEssential marriage))"
  using assms by blast

lemma acts_and_words_may_directly_make_a_bond_which_is_dispositive_for_grace_through_divine_institution:
  fixes acts words :: "'e"
    and bond :: "'f"
    and constitutive :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and divinelyInstituted disposesToGrace :: "'f \<Rightarrow> bool"
  assumes "constitutive acts bond \<and> constitutive words bond"
      "divinelyInstituted bond"
      "(\<forall> r. divinelyInstituted r \<longrightarrow> disposesToGrace r)"
  shows "(\<exists> r. constitutive acts r \<and> constitutive words r \<and> disposesToGrace r)"
  using assms by blast

lemma an_alternative_spiritual_remedy_defeats_the_inference_that_every_person_needing_a_remedy_must_marry:
  fixes unmarried :: "'e"
    and spiritualExercises :: "'f"
    and wounded marries :: "'e \<Rightarrow> bool"
    and effectiveFor :: "'f \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "wounded unmarried"
      "\<not> marries unmarried"
      "effectiveFor spiritualExercises unmarried"
  shows "((\<exists> person. wounded person \<and> \<not> marries person \<and> (\<exists> remedy. effectiveFor remedy person))) \<and> \<not> ((\<forall> p. wounded p \<longrightarrow> marries p))"
  using assms by blast

lemma restraint_at_the_root_and_two_acts_of_remedy_can_be_distinguished_within_one_marriage:
  fixes act :: "'e"
    and graceAtRoot orderedByReason withinMarriage divertsFromWrong :: "'e \<Rightarrow> bool"
    and restrainsRoot honorableAct occasionsFewerWrongActs :: "'e \<Rightarrow> bool"
  assumes "graceAtRoot act \<and> orderedByReason act \<and> withinMarriage act \<and> divertsFromWrong act"
      "(\<forall> x. graceAtRoot x \<longrightarrow> restrainsRoot x)"
      "(\<forall> x. orderedByReason x \<longrightarrow> withinMarriage x \<longrightarrow> honorableAct x)"
      "(\<forall> x. divertsFromWrong x \<longrightarrow> occasionsFewerWrongActs x)"
  shows "restrainsRoot act \<and> honorableAct act \<and> occasionsFewerWrongActs act"
  using assms by blast

lemma the_genesis_formula_would_make_consummation_constitutive_if_being_one_flesh_expressed_only_first_perfection:
  fixes bond :: "'e"
    and completeInBeing oneFlesh consummated :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. completeInBeing x \<longrightarrow> oneFlesh x)"
      "(\<forall> x. oneFlesh x \<longrightarrow> consummated x)"
  shows "completeInBeing bond \<longrightarrow> consummated bond"
  using assms by blast

lemma the_significance_of_consummation_would_make_it_essential_if_every_signification_were_essential_to_constitution:
  fixes consummation :: "'e"
    and bodilyConformity :: "'f"
    and signifies :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and essential :: "'e \<Rightarrow> bool"
  assumes "signifies consummation bodilyConformity"
      "(\<forall> x y. signifies x y \<longrightarrow> essential x)"
  shows "essential consummation"
  using assms by blast

lemma procreation_requires_the_proper_act_but_its_necessity_for_constitution_requires_identifying_bond_and_attained_end:
  fixes relation :: "'e"
    and constituted attainedEnd consummated :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. attainedEnd x \<longrightarrow> consummated x)"
      "(\<forall> x. constituted x \<longrightarrow> attainedEnd x)"
  shows "constituted relation \<longrightarrow> consummated relation"
  using assms by blast

lemma the_need_for_an_exercised_remedy_would_exclude_the_unconsummated_bond_if_no_remedy_were_given_by_grace:
  fixes bond :: "'e"
    and sacrament remedialByExercise consummated :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. sacrament x \<longrightarrow> remedialByExercise x)"
      "(\<forall> x. remedialByExercise x \<longrightarrow> consummated x)"
  shows "sacrament bond \<longrightarrow> consummated bond"
  using assms by blast

lemma the_account_of_marriage_in_paradise_supplies_a_counterexample_to_necessary_prior_consummation:
  fixes eden :: "'e"
    and married consummated :: "'e \<Rightarrow> bool"
  assumes "married eden \<and> \<not> consummated eden"
  shows "\<not> ((\<forall> x. married x \<longrightarrow> consummated x))"
  using assms by blast

lemma the_more_holy_unconsummated_union_is_a_counterexample_to_consummation_as_a_condition_of_sanctity:
  fixes union :: "'e"
    and holy consummated :: "'e \<Rightarrow> bool"
  assumes "holy union \<and> \<not> consummated union"
  shows "\<not> ((\<forall> x. holy x \<longrightarrow> consummated x))"
  using assms by blast

lemma an_operation_can_make_a_prior_capacity_known_without_first_constituting_that_capacity:
  fixes relation :: "'e"
    and hasCapacity hasOperated knownThroughAct :: "'e \<Rightarrow> bool"
  assumes "hasCapacity relation"
      "hasOperated relation"
      "(\<forall> x. hasCapacity x \<longrightarrow> hasOperated x \<longrightarrow> knownThroughAct x)"
  shows "hasCapacity relation \<and> knownThroughAct relation"
  using assms by blast

lemma the_union_signified_by_consummation_falls_outside_the_necessity_rule_for_a_contained_reality:
  fixes consummation :: "'e"
    and bodilyConformity :: "'f"
    and signifies :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and contained :: "'f \<Rightarrow> bool"
  assumes "signifies consummation bodilyConformity"
      "\<not> contained bodilyConformity"
      "(\<forall> y. signifies consummation y \<longrightarrow> y = bodilyConformity)"
  shows "((\<exists> y. signifies consummation y)) \<and> \<not> ((\<exists> y. signifies consummation y \<and> contained y))"
  using assms by blast

lemma necessity_as_a_means_to_an_end_leaves_room_for_an_established_bond_awaiting_its_operation:
  fixes union :: "'e"
    and constituted achievedEnd properAct :: "'e \<Rightarrow> bool"
  assumes "constituted union"
      "\<not> properAct union"
      "(\<forall> x. achievedEnd x \<longrightarrow> properAct x)"
  shows "constituted union \<and> \<not> achievedEnd union"
  using assms by blast

lemma the_grace_of_a_constituted_bond_can_supply_a_remedy_before_the_remedy_of_exercise:
  fixes union :: "'e"
    and constituted givesGrace operated remedyByGrace remedyByAct :: "'e \<Rightarrow> bool"
  assumes "constituted union \<and> givesGrace union"
      "\<not> operated union"
      "(\<forall> x. givesGrace x \<longrightarrow> remedyByGrace x)"
      "(\<forall> x. remedyByAct x \<longrightarrow> operated x)"
  shows "constituted union \<and> remedyByGrace union \<and> \<not> remedyByAct union"
  using assms by blast

end
